// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

/**
 * \file
 * \brief Opaque predicate pruning Action on Ghidra SSA P-code
 */

#include "DeobfOpaqueAction.h"

#include <block.hh>
#include <op.hh>
#include <varnode.hh>

#include <algorithm>
#include <cstdint>
#include <unordered_map>
#include <vector>

using namespace ghidra;

namespace rz_ghidra_deobf {

namespace {

constexpr int kMaxEvalDepth = 12;

struct KnownBits {
	uintb zeros = 0; ///< Bits proven to be 0 (within width mask)
	uintb ones = 0;  ///< Bits proven to be 1 (within width mask)
};

template <typename T>
struct MemoEntry {
	T val{};
	int depth = 0;          ///< Depth at which val was computed (smaller = more budget)
	bool truncated = false; ///< True if any recursive query hit kMaxEvalDepth or a cycle
	bool active = false;    ///< Cycle guard for active recursion stack
};

struct OpaqueEvalCtx {
	std::unordered_map<const Varnode *, MemoEntry<KnownBits>> kb_memo;
	std::unordered_map<const Varnode *, MemoEntry<uint8_t>> mod8_memo;
	std::unordered_map<const Varnode *, MemoEntry<uint8_t>> mod3_memo;

	void clear() {
		kb_memo.clear();
		mod8_memo.clear();
		mod3_memo.clear();
	}
};

static bool vnSame(const Varnode *a, const Varnode *b) {
	if (a == b) {
		return true;
	}
	if (!a || !b || a->getSize() != b->getSize()) {
		return false;
	}
	if (a->isConstant() && b->isConstant()) {
		return a->getOffset() == b->getOffset();
	}
	if (a->isWritten() && b->isWritten()) {
		const PcodeOp *da = a->getDef();
		const PcodeOp *db = b->getDef();
		if (da && db && da->isCseMatch(db)) {
			return true;
		}
	}
	return false;
}

static int64_t signExtendWidth(uintb v, int bits) {
	if (bits >= 64) {
		return static_cast<int64_t>(v);
	}
	uintb mask = (static_cast<uintb>(1ULL) << bits) - 1;
	uintb sign = static_cast<uintb>(1ULL) << (bits - 1);
	v &= mask;
	if (v & sign) {
		return static_cast<int64_t>(v | ~mask);
	}
	return static_cast<int64_t>(v);
}

static int countTrailingZeros(uintb v) {
	int c = 0;
	while ((v & 1ULL) == 0 && c < 64) {
		v >>= 1;
		++c;
	}
	return c;
}

static const Varnode *stripLowPreservingCast(const Varnode *vn) {
	for (int i = 0; i < 4 && vn && vn->isWritten(); i++) {
		const PcodeOp *def = vn->getDef();
		OpCode opc = def->code();
		if (opc == CPUI_COPY || opc == CPUI_CAST || opc == CPUI_INT_ZEXT || opc == CPUI_INT_SEXT) {
			if (def->getIn(0)->getSize() >= 1) {
				vn = def->getIn(0);
				continue;
			}
		} else if (opc == CPUI_SUBPIECE && def->getIn(1)->isConstant() && def->getIn(1)->getOffset() == 0) {
			if (vn->getSize() >= 1) {
				vn = def->getIn(0);
				continue;
			}
		}
		break;
	}
	return vn;
}

static const Varnode *stripUnsignedValueCast(const Varnode *vn) {
	for (int i = 0; i < 4 && vn && vn->isWritten(); i++) {
		const PcodeOp *def = vn->getDef();
		OpCode opc = def->code();
		if (opc == CPUI_COPY || opc == CPUI_CAST || opc == CPUI_INT_ZEXT) {
			if (def->getIn(0)->getSize() >= 1) {
				vn = def->getIn(0);
				continue;
			}
		}
		break;
	}
	return vn;
}

static bool matchNegatedConst(const Varnode *vn, const Varnode *&inner) {
	if (!vn || !vn->isWritten() || vn->getSize() <= 0 || vn->getSize() > 8) {
		return false;
	}
	const PcodeOp *def = vn->getDef();
	if (def->code() == CPUI_INT_2COMP) {
		inner = def->getIn(0);
		return inner->getSize() == vn->getSize();
	}
	if (def->code() == CPUI_INT_MULT) {
		uintb mask = calc_mask(vn->getSize());
		const Varnode *m0 = def->getIn(0);
		const Varnode *m1 = def->getIn(1);
		if (m1->isConstant() && (m1->getOffset() & mask) == mask) {
			inner = m0;
			return inner->getSize() == vn->getSize();
		}
		if (m0->isConstant() && (m0->getOffset() & mask) == mask) {
			inner = m1;
			return inner->getSize() == vn->getSize();
		}
	}
	return false;
}

/**
 * \brief Check if \p other == (neg_sign ? -base : +base) + c_out (mod 8),
 *        matching ADD(base, c), SUB(base, c), SUB(c, base), ADD(c, -base), etc.
 */
static bool matchAffineMod8OneWay(const Varnode *base, const Varnode *other, bool &neg_sign, uint8_t &c_out) {
	const Varnode *sb = stripLowPreservingCast(base);
	const Varnode *so = stripLowPreservingCast(other);
	if (vnSame(sb, so)) {
		neg_sign = false;
		c_out = 0;
		return true;
	}
	if (!so || !so->isWritten() || so->getSize() <= 0 || so->getSize() > 8) {
		return false;
	}
	const PcodeOp *def = so->getDef();
	OpCode opc = def->code();
	if (opc == CPUI_INT_ADD) {
		const Varnode *i0 = def->getIn(0);
		const Varnode *i1 = def->getIn(1);
		const Varnode *var_in = nullptr;
		uintb c = 0;
		if (i1->isConstant()) {
			var_in = i0;
			c = i1->getOffset();
		} else if (i0->isConstant()) {
			var_in = i1;
			c = i0->getOffset();
		} else {
			return false;
		}
		if (vnSame(sb, stripLowPreservingCast(var_in))) {
			neg_sign = false;
			c_out = static_cast<uint8_t>(c & 7u);
			return true;
		}
		const Varnode *neg_inner = nullptr;
		if (matchNegatedConst(var_in, neg_inner) && vnSame(sb, stripLowPreservingCast(neg_inner))) {
			neg_sign = true;
			c_out = static_cast<uint8_t>(c & 7u);
			return true;
		}
		return false;
	}
	if (opc == CPUI_INT_SUB) {
		const Varnode *i0 = def->getIn(0);
		const Varnode *i1 = def->getIn(1);
		if (i1->isConstant() && vnSame(sb, stripLowPreservingCast(i0))) {
			neg_sign = false;
			c_out = static_cast<uint8_t>((8u - (i1->getOffset() & 7u)) & 7u);
			return true;
		}
		if (i0->isConstant() && vnSame(sb, stripLowPreservingCast(i1))) {
			neg_sign = true;
			c_out = static_cast<uint8_t>(i0->getOffset() & 7u);
			return true;
		}
		return false;
	}
	const Varnode *neg_inner = nullptr;
	if (matchNegatedConst(so, neg_inner) && vnSame(sb, stripLowPreservingCast(neg_inner))) {
		neg_sign = true;
		c_out = 0;
		return true;
	}
	return false;
}

static KnownBits kbAddCarry(const KnownBits &a, const KnownBits &b, uintb carry, uintb full) {
	/* Standard sound known-bits addition with constant carry-in (0 or 1):
	 * min_sum = a.ones + b.ones + carry, max_sum = a_max + b_max + carry.
	 * On bits where both a and b are known, a_min[k]==a_max[k] and b_min[k]==b_max[k],
	 * so min_sum[k]==max_sum[k] iff carry_in(k) is constant. */
	uintb a_max = (~a.zeros) & full;
	uintb b_max = (~b.zeros) & full;
	uintb min_sum = (a.ones + b.ones + carry) & full;
	uintb max_sum = (a_max + b_max + carry) & full;
	uintb known_carry = ~(min_sum ^ max_sum) & full;
	uintb a_known = (a.zeros | a.ones) & full;
	uintb b_known = (b.zeros | b.ones) & full;
	uintb both_known = a_known & b_known;
	uintb known_out = both_known & known_carry;
	KnownBits out;
	out.ones = known_out & min_sum;
	out.zeros = known_out & (~min_sum);
	return out;
}

/**
 * \brief Sound bottom-up memoized known-bits analysis (must-zero and must-one masks)
 *        over pure integer/bitwise SSA ops.
 *
 * Tracks depth-truncation so a deep depth-truncated TOP never poisons shallower queries.
 */
static KnownBits evalKnownBitsLocal(const Varnode *vn, int depth, OpaqueEvalCtx &ctx, bool &out_truncated) {
	if (!vn || vn->getSize() <= 0 || vn->getSize() > 8) {
		return { 0, 0 };
	}
	uintb full = calc_mask(vn->getSize());
	if (vn->isConstant()) {
		uintb v = vn->getOffset() & full;
		return { (~v) & full, v };
	}
	if (!vn->isWritten()) {
		return { 0, 0 };
	}
	if (depth > kMaxEvalDepth) {
		out_truncated = true;
		return { 0, 0 };
	}

	auto it = ctx.kb_memo.find(vn);
	bool had_prev = (it != ctx.kb_memo.end());
	MemoEntry<KnownBits> prev_entry{};
	if (had_prev) {
		const auto &entry = it->second;
		if (entry.active) {
			out_truncated = true;
			return { 0, 0 };
		}
		if (!entry.truncated) {
			return entry.val;
		}
		if (depth >= entry.depth) {
			out_truncated = true;
			return entry.val;
		}
		prev_entry = entry;
	}

	auto &slot = ctx.kb_memo[vn];
	slot.active = true;

	bool local_trunc = false;
	const PcodeOp *def = vn->getDef();
	KnownBits res{ 0, 0 };
	if (def) {
		const int bits = vn->getSize() * 8;
		switch (def->code()) {
		case CPUI_COPY:
		case CPUI_CAST: {
			KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
			res = { a.zeros & full, a.ones & full };
			break;
		}
		case CPUI_INT_ZEXT: {
			const Varnode *in0 = def->getIn(0);
			if (in0 && in0->getSize() > 0 && in0->getSize() <= 8) {
				uintb in_mask = calc_mask(in0->getSize());
				KnownBits a = evalKnownBitsLocal(in0, depth + 1, ctx, local_trunc);
				res.zeros = ((a.zeros & in_mask) | (full & ~in_mask)) & full;
				res.ones = a.ones & in_mask & full;
			}
			break;
		}
		case CPUI_INT_SEXT: {
			const Varnode *in0 = def->getIn(0);
			if (in0 && in0->getSize() > 0 && in0->getSize() <= 8) {
				uintb in_mask = calc_mask(in0->getSize());
				uintb sign_bit = static_cast<uintb>(1ULL) << (in0->getSize() * 8 - 1);
				KnownBits a = evalKnownBitsLocal(in0, depth + 1, ctx, local_trunc);
				res.zeros = a.zeros & in_mask;
				res.ones = a.ones & in_mask;
				if (a.zeros & sign_bit) {
					res.zeros |= (full & ~in_mask);
				} else if (a.ones & sign_bit) {
					res.ones |= (full & ~in_mask);
				}
			}
			break;
		}
		case CPUI_SUBPIECE:
			if (def->getIn(1)->isConstant()) {
				const Varnode *in0 = def->getIn(0);
				uintb sh = def->getIn(1)->getOffset();
				if (in0 && in0->getSize() > 0 && in0->getSize() <= 8) {
					if (sh < static_cast<uintb>(in0->getSize())) {
						KnownBits a = evalKnownBitsLocal(in0, depth + 1, ctx, local_trunc);
						res.zeros = (a.zeros >> (sh * 8)) & full;
						res.ones = (a.ones >> (sh * 8)) & full;
					}
				}
			}
			break;
		case CPUI_PIECE: {
			const Varnode *hi_vn = def->getIn(0);
			const Varnode *lo_vn = def->getIn(1);
			if (hi_vn && lo_vn && hi_vn->getSize() > 0 && lo_vn->getSize() > 0 &&
				hi_vn->getSize() + lo_vn->getSize() == vn->getSize()) {
				int lo_bits = lo_vn->getSize() * 8;
				uintb lo_mask = calc_mask(lo_vn->getSize());
				KnownBits hi = evalKnownBitsLocal(hi_vn, depth + 1, ctx, local_trunc);
				KnownBits lo = evalKnownBitsLocal(lo_vn, depth + 1, ctx, local_trunc);
				res.zeros = ((hi.zeros << lo_bits) | (lo.zeros & lo_mask)) & full;
				res.ones = ((hi.ones << lo_bits) | (lo.ones & lo_mask)) & full;
			}
			break;
		}
		case CPUI_INT_NEGATE: {
			KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
			res = { a.ones & full, a.zeros & full };
			break;
		}
		case CPUI_INT_2COMP: {
			KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
			KnownBits inv{ a.ones & full, a.zeros & full };
			KnownBits zero{ full, 0 };
			res = kbAddCarry(inv, zero, 1, full);
			break;
		}
		case CPUI_INT_AND: {
			KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
			KnownBits b = evalKnownBitsLocal(def->getIn(1), depth + 1, ctx, local_trunc);
			res.zeros = (a.zeros | b.zeros) & full;
			res.ones = (a.ones & b.ones) & full;
			break;
		}
		case CPUI_INT_OR: {
			KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
			KnownBits b = evalKnownBitsLocal(def->getIn(1), depth + 1, ctx, local_trunc);
			res.zeros = (a.zeros & b.zeros) & full;
			res.ones = (a.ones | b.ones) & full;
			break;
		}
		case CPUI_INT_XOR: {
			KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
			KnownBits b = evalKnownBitsLocal(def->getIn(1), depth + 1, ctx, local_trunc);
			res.zeros = ((a.zeros & b.zeros) | (a.ones & b.ones)) & full;
			res.ones = ((a.zeros & b.ones) | (a.ones & b.zeros)) & full;
			break;
		}
		case CPUI_INT_ADD: {
			KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
			KnownBits b = evalKnownBitsLocal(def->getIn(1), depth + 1, ctx, local_trunc);
			res = kbAddCarry(a, b, 0, full);
			break;
		}
		case CPUI_INT_SUB: {
			KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
			KnownBits b = evalKnownBitsLocal(def->getIn(1), depth + 1, ctx, local_trunc);
			KnownBits inv_b{ b.ones & full, b.zeros & full };
			res = kbAddCarry(a, inv_b, 1, full);
			break;
		}
		case CPUI_INT_MULT: {
			const Varnode *in0 = def->getIn(0);
			const Varnode *in1 = def->getIn(1);
			if (in0->isConstant() && !in1->isConstant()) {
				std::swap(in0, in1);
			}
			/* Exact power-of-2 shift fast path (recovers known zero bits after RuleShift2Mult). */
			if (in1->isConstant()) {
				uintb c = in1->getOffset() & full;
				if (c == 0) {
					res = { full, 0 };
					break;
				}
				if ((c & (c - 1)) == 0) {
					int sh = countTrailingZeros(c);
					KnownBits a = evalKnownBitsLocal(in0, depth + 1, ctx, local_trunc);
					if (sh >= bits) {
						res = { full, 0 };
					} else if (sh == 0) {
						res = { a.zeros & full, a.ones & full };
					} else {
						uintb low_zeros = (static_cast<uintb>(1ULL) << sh) - 1;
						res.zeros = ((a.zeros << sh) | low_zeros) & full;
						res.ones = (a.ones << sh) & full;
					}
					break;
				}
			}
			/* General sound shift-and-add known-bits multiplication */
			KnownBits a = evalKnownBitsLocal(in0, depth + 1, ctx, local_trunc);
			KnownBits b = evalKnownBitsLocal(in1, depth + 1, ctx, local_trunc);
			KnownBits acc{ full, 0 };
			for (int k = 0; k < bits; ++k) {
				uintb bit_k = static_cast<uintb>(1ULL) << k;
				if (b.zeros & bit_k) {
					continue;
				}
				uintb low_zeros = (k == 0) ? 0 : ((static_cast<uintb>(1ULL) << k) - 1);
				KnownBits pk;
				pk.zeros = ((a.zeros << k) | low_zeros) & full;
				pk.ones = (b.ones & bit_k) ? ((a.ones << k) & full) : 0;
				acc = kbAddCarry(acc, pk, 0, full);
				if (acc.zeros == 0 && acc.ones == 0) {
					break;
				}
			}
			res = acc;
			break;
		}
		case CPUI_INT_LEFT:
			if (def->getIn(1)->isConstant()) {
				uintb sh = def->getIn(1)->getOffset();
				if (sh >= static_cast<uintb>(bits)) {
					res = { full, 0 };
				} else if (sh == 0) {
					KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
					res = { a.zeros & full, a.ones & full };
				} else {
					KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
					uintb low_zeros = (static_cast<uintb>(1ULL) << sh) - 1;
					res.zeros = ((a.zeros << sh) | low_zeros) & full;
					res.ones = (a.ones << sh) & full;
				}
			}
			break;
		case CPUI_INT_RIGHT:
			if (def->getIn(1)->isConstant()) {
				uintb sh = def->getIn(1)->getOffset();
				if (sh >= static_cast<uintb>(bits)) {
					res = { full, 0 };
				} else if (sh == 0) {
					KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
					res = { a.zeros & full, a.ones & full };
				} else {
					KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
					uintb hi_zeros = full & ~(full >> sh);
					res.zeros = ((a.zeros >> sh) | hi_zeros) & full;
					res.ones = (a.ones >> sh) & full;
				}
			}
			break;
		case CPUI_INT_SRIGHT:
			if (def->getIn(1)->isConstant()) {
				uintb sh = def->getIn(1)->getOffset();
				KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
				uintb sign_bit = static_cast<uintb>(1ULL) << (bits - 1);
				if (sh >= static_cast<uintb>(bits)) {
					if (a.zeros & sign_bit) {
						res = { full, 0 };
					} else if (a.ones & sign_bit) {
						res = { 0, full };
					}
				} else if (sh == 0) {
					res = { a.zeros & full, a.ones & full };
				} else {
					uintb hi_mask = full & ~(full >> sh);
					res.zeros = (a.zeros >> sh) & full;
					res.ones = (a.ones >> sh) & full;
					if (a.zeros & sign_bit) {
						res.zeros |= hi_mask;
					} else if (a.ones & sign_bit) {
						res.ones |= hi_mask;
					}
				}
			}
			break;
		case CPUI_INT_REM:
			if (def->getIn(1)->isConstant()) {
				uintb d = def->getIn(1)->getOffset() & full;
				if (d == 1) {
					res = { full, 0 };
				} else if (d > 1) {
					/* 0 <= v % d <= d - 1, so all bits above msb(d - 1) are guaranteed 0. */
					uintb max_rem = d - 1;
					uintb cover = max_rem;
					cover |= cover >> 1;
					cover |= cover >> 2;
					cover |= cover >> 4;
					cover |= cover >> 8;
					cover |= cover >> 16;
					cover |= cover >> 32;
					res.zeros = (~cover) & full;
					res.ones = 0;
				}
			}
			break;
		default:
			break;
		}
	}

	res.zeros &= full;
	res.ones &= full;
	if (res.zeros & res.ones) {
		uintb conflict = res.zeros & res.ones;
		res.zeros &= ~conflict;
		res.ones &= ~conflict;
	}

	auto &final_slot = ctx.kb_memo[vn];
	if (!had_prev || !local_trunc || depth < prev_entry.depth) {
		final_slot.val = res;
		final_slot.depth = depth;
		final_slot.truncated = local_trunc;
	} else {
		final_slot = prev_entry;
	}
	final_slot.active = false;
	if (local_trunc) {
		out_truncated = true;
	}
	return res;
}

static void computeSignedBounds(const Varnode *vn, int depth, OpaqueEvalCtx &ctx, bool &out_truncated,
	int64_t &lo, int64_t &hi) {
	int bits = vn->getSize() * 8;
	uintb full = calc_mask(vn->getSize());
	uintb sign = static_cast<uintb>(1ULL) << (bits - 1);
	KnownBits k = evalKnownBitsLocal(vn, depth, ctx, out_truncated);
	uintb umin = k.ones & full;
	uintb umax = (~k.zeros) & full;
	if ((k.zeros & sign) || (k.ones & sign)) {
		lo = signExtendWidth(umin, bits);
		hi = signExtendWidth(umax, bits);
	} else {
		lo = signExtendWidth(umin | sign, bits);
		hi = signExtendWidth(umax & ~sign, bits);
	}
	/* Tighten for sign-extension from a narrower width (e.g. int8_t -> int32_t) */
	if (vn->isWritten() && vn->getDef()->code() == CPUI_INT_SEXT) {
		const Varnode *in0 = vn->getDef()->getIn(0);
		if (in0 && in0->getSize() > 0 && in0->getSize() < vn->getSize() && in0->getSize() <= 8) {
			int64_t in_lo = 0, in_hi = 0;
			computeSignedBounds(in0, depth + 1, ctx, out_truncated, in_lo, in_hi);
			if (in_lo > lo) {
				lo = in_lo;
			}
			if (in_hi < hi) {
				hi = in_hi;
			}
		}
	}
}

/**
 * \brief Sound 8-bit bitmask of possible residues modulo 8 for \p vn (bit r set iff vn % 8 may be r).
 *
 * Exact for every byte width >= 1 because 8 divides 2^(8*k) for all k >= 1.
 * Strictly subsumes mod-4 and mod-2 parity reasoning.
 */
static uint8_t evalMod8Mask(const Varnode *vn, int depth, OpaqueEvalCtx &ctx, bool &out_truncated) {
	if (!vn || vn->getSize() < 1) {
		return 0xff;
	}
	if (vn->isConstant()) {
		return static_cast<uint8_t>(1u << (vn->getOffset() & 7u));
	}
	if (depth > kMaxEvalDepth) {
		out_truncated = true;
		return 0xff;
	}

	auto memo_it = ctx.mod8_memo.find(vn);
	bool had_prev = (memo_it != ctx.mod8_memo.end());
	MemoEntry<uint8_t> prev_entry{};
	if (had_prev) {
		const auto &entry = memo_it->second;
		if (entry.active) {
			out_truncated = true;
			return 0xff;
		}
		if (!entry.truncated) {
			return entry.val;
		}
		if (depth >= entry.depth) {
			out_truncated = true;
			return entry.val;
		}
		prev_entry = entry;
	}

	auto &slot = ctx.mod8_memo[vn];
	slot.active = true;

	bool local_trunc = false;
	uint8_t kb_mask = 0;
	KnownBits kb = evalKnownBitsLocal(vn, depth + 1, ctx, local_trunc);
	uintb must_zero = kb.zeros & 7u;
	uintb must_one = kb.ones & 7u;
	for (uint8_t r = 0; r < 8; r++) {
		if ((r & must_zero) == 0 && (r & must_one) == must_one) {
			kb_mask |= static_cast<uint8_t>(1u << r);
		}
	}
	if (kb_mask == 0) {
		kb_mask = 0xff;
	}

	uint8_t res = 0xff;
	if (vn->isWritten()) {
		const PcodeOp *def = vn->getDef();
		OpCode opc = def->code();
		switch (opc) {
		case CPUI_COPY:
		case CPUI_CAST:
		case CPUI_INT_ZEXT:
		case CPUI_INT_SEXT:
			res = evalMod8Mask(def->getIn(0), depth + 1, ctx, local_trunc);
			break;
		case CPUI_SUBPIECE:
			if (def->getIn(1)->isConstant() && def->getIn(1)->getOffset() == 0) {
				res = evalMod8Mask(def->getIn(0), depth + 1, ctx, local_trunc);
			}
			break;
		case CPUI_PIECE:
			/* lo has size >= 1 byte, so hi << (lo_size * 8) is a multiple of 256 == 0 (mod 8). */
			if (def->getIn(1) && def->getIn(1)->getSize() >= 1) {
				res = evalMod8Mask(def->getIn(1), depth + 1, ctx, local_trunc);
			}
			break;
		case CPUI_INT_2COMP: {
			uint8_t m = evalMod8Mask(def->getIn(0), depth + 1, ctx, local_trunc);
			if (m != 0) {
				res = 0;
				for (uint8_t r = 0; r < 8; r++) {
					if (m & (1u << r)) {
						res |= static_cast<uint8_t>(1u << ((8u - r) & 7u));
					}
				}
			}
			break;
		}
		case CPUI_INT_NEGATE: {
			uint8_t m = evalMod8Mask(def->getIn(0), depth + 1, ctx, local_trunc);
			if (m != 0) {
				res = 0;
				for (uint8_t r = 0; r < 8; r++) {
					if (m & (1u << r)) {
						res |= static_cast<uint8_t>(1u << ((~r) & 7u));
					}
				}
			}
			break;
		}
		case CPUI_INT_ADD:
		case CPUI_INT_SUB:
		case CPUI_INT_AND:
		case CPUI_INT_OR:
		case CPUI_INT_XOR: {
			uint8_t m0 = evalMod8Mask(def->getIn(0), depth + 1, ctx, local_trunc);
			uint8_t m1 = evalMod8Mask(def->getIn(1), depth + 1, ctx, local_trunc);
			if (m0 != 0 && m1 != 0) {
				res = 0;
				for (uint8_t a = 0; a < 8; a++) {
					if (!(m0 & (1u << a))) {
						continue;
					}
					for (uint8_t b = 0; b < 8; b++) {
						if (!(m1 & (1u << b))) {
							continue;
						}
						uint8_t v = 0;
						if (opc == CPUI_INT_ADD) {
							v = (a + b) & 7u;
						} else if (opc == CPUI_INT_SUB) {
							v = (a - b) & 7u;
						} else if (opc == CPUI_INT_AND) {
							v = a & b;
						} else if (opc == CPUI_INT_OR) {
							v = a | b;
						} else {
							v = a ^ b;
						}
						res |= static_cast<uint8_t>(1u << v);
					}
				}
			}
			break;
		}
		case CPUI_INT_MULT: {
			const Varnode *i0 = def->getIn(0);
			const Varnode *i1 = def->getIn(1);
			uint8_t m0 = evalMod8Mask(i0, depth + 1, ctx, local_trunc);
			uint8_t m1 = evalMod8Mask(i1, depth + 1, ctx, local_trunc);
			if (m0 != 0 && m1 != 0) {
				uint8_t prod = 0;
				for (uint8_t a = 0; a < 8; a++) {
					if (!(m0 & (1u << a))) {
						continue;
					}
					for (uint8_t b = 0; b < 8; b++) {
						if (m1 & (1u << b)) {
							prod |= static_cast<uint8_t>(1u << ((a * b) & 7u));
						}
					}
				}
				/* Refine with exact relational product when i1 == (+/- i0 + c) or i0 == (+/- i1 + c) (mod 8).
				 * Covers x*x, x*(x+c) for any c, and x*(c-x), intersecting with pairwise m0*m1. */
				bool neg_sign = false;
				uint8_t c_mod8 = 0;
				if (matchAffineMod8OneWay(i0, i1, neg_sign, c_mod8)) {
					uint8_t rel = 0;
					for (uint8_t a = 0; a < 8; a++) {
						if (!(m0 & (1u << a))) {
							continue;
						}
						uint8_t other_r = neg_sign ? static_cast<uint8_t>((c_mod8 - a) & 7u)
									   : static_cast<uint8_t>((a + c_mod8) & 7u);
						rel |= static_cast<uint8_t>(1u << ((a * other_r) & 7u));
					}
					prod &= rel;
				} else if (matchAffineMod8OneWay(i1, i0, neg_sign, c_mod8)) {
					uint8_t rel = 0;
					for (uint8_t b = 0; b < 8; b++) {
						if (!(m1 & (1u << b))) {
							continue;
						}
						uint8_t other_r = neg_sign ? static_cast<uint8_t>((c_mod8 - b) & 7u)
									   : static_cast<uint8_t>((b + c_mod8) & 7u);
						rel |= static_cast<uint8_t>(1u << ((b * other_r) & 7u));
					}
					prod &= rel;
				}
				if (prod != 0) {
					res = prod;
				}
			}
			break;
		}
		case CPUI_INT_LEFT:
			if (def->getIn(1)->isConstant()) {
				uintb sh = def->getIn(1)->getOffset();
				if (sh >= 3) {
					res = 0x01; /* multiple of 8 */
				} else if (sh == 0) {
					res = evalMod8Mask(def->getIn(0), depth + 1, ctx, local_trunc);
				} else {
					uint8_t m = evalMod8Mask(def->getIn(0), depth + 1, ctx, local_trunc);
					if (m != 0) {
						res = 0;
						for (uint8_t a = 0; a < 8; a++) {
							if (m & (1u << a)) {
								res |= static_cast<uint8_t>(1u << ((a << sh) & 7u));
							}
						}
					}
				}
			}
			break;
		case CPUI_INT_REM:
		case CPUI_INT_SREM:
			if (def->getIn(1)->isConstant()) {
				uintb d = def->getIn(1)->getOffset();
				if (d == 2 || d == 4 || d == 8) {
					const Varnode *in0 = def->getIn(0);
					uint8_t m = evalMod8Mask(in0, depth + 1, ctx, local_trunc);
					if (m != 0) {
						uint8_t dmask = static_cast<uint8_t>(d - 1);
						bool all_div = true;
						for (uint8_t r = 0; r < 8; r++) {
							if ((m & (1u << r)) && (r & dmask) != 0) {
								all_div = false;
								break;
							}
						}
						if (all_div) {
							res = 0x01;
						} else if (opc == CPUI_INT_REM) {
							res = 0;
							for (uint8_t r = 0; r < 8; r++) {
								if (m & (1u << r)) {
									res |= static_cast<uint8_t>(1u << (r & dmask));
								}
							}
						} else if (in0 && in0->getSize() > 0 && in0->getSize() <= 8) {
							KnownBits kin = evalKnownBitsLocal(in0, depth + 1, ctx, local_trunc);
							uintb sign_bit = static_cast<uintb>(1ULL) << (in0->getSize() * 8 - 1);
							if (kin.zeros & sign_bit) {
								res = 0;
								for (uint8_t r = 0; r < 8; r++) {
									if (m & (1u << r)) {
										res |= static_cast<uint8_t>(1u << (r & dmask));
									}
								}
							}
						}
					}
				}
			}
			break;
		default:
			break;
		}
	}

	uint8_t combined = static_cast<uint8_t>(res & kb_mask);
	if (combined == 0) {
		combined = kb_mask;
	}
	auto &final_slot = ctx.mod8_memo[vn];
	if (!had_prev || !local_trunc || depth < prev_entry.depth) {
		final_slot.val = combined;
		final_slot.depth = depth;
		final_slot.truncated = local_trunc;
	} else {
		final_slot = prev_entry;
	}
	final_slot.active = false;
	if (local_trunc) {
		out_truncated = true;
	}
	return combined;
}

static void collectMulFactors(const Varnode *vn, int depth, int4 sz, std::vector<const Varnode *> &out) {
	if (!vn || vn->getSize() != sz) {
		out.push_back(vn);
		return;
	}
	if (depth < 2 && out.size() < 4 && vn->isWritten() && vn->getDef()->code() == CPUI_INT_MULT) {
		const PcodeOp *def = vn->getDef();
		if (def->getIn(0)->getSize() == sz && def->getIn(1)->getSize() == sz && out.size() + 1 < 4) {
			collectMulFactors(def->getIn(0), depth + 1, sz, out);
			collectMulFactors(def->getIn(1), depth + 1, sz, out);
			return;
		}
	}
	out.push_back(vn);
}

struct SmallOffsetFactor {
	const Varnode *base;
	int64_t offset;
};

static bool decomposeSmallOffset(const Varnode *vn, bool allow_sext, SmallOffsetFactor &out) {
	if (!vn || vn->getSize() <= 0 || vn->getSize() > 8) {
		return false;
	}
	const Varnode *s = allow_sext ? stripLowPreservingCast(vn) : stripUnsignedValueCast(vn);
	if (s && s->isWritten()) {
		const PcodeOp *def = s->getDef();
		int bits = s->getSize() * 8;
		if (def->code() == CPUI_INT_ADD) {
			const Varnode *i0 = def->getIn(0);
			const Varnode *i1 = def->getIn(1);
			const Varnode *var_in = nullptr;
			int64_t c = 0;
			if (i1->isConstant()) {
				var_in = i0;
				c = signExtendWidth(i1->getOffset(), bits);
			} else if (i0->isConstant()) {
				var_in = i1;
				c = signExtendWidth(i0->getOffset(), bits);
			}
			if (var_in && c >= -8 && c <= 8) {
				out.base = allow_sext ? stripLowPreservingCast(var_in) : stripUnsignedValueCast(var_in);
				out.offset = c;
				return out.base != nullptr;
			}
		} else if (def->code() == CPUI_INT_SUB && def->getIn(1)->isConstant()) {
			int64_t c = signExtendWidth(def->getIn(1)->getOffset(), bits);
			if (c >= -8 && c <= 8) {
				out.base = allow_sext ? stripLowPreservingCast(def->getIn(0)) : stripUnsignedValueCast(def->getIn(0));
				out.offset = -c;
				return out.base != nullptr;
			}
		}
	}
	out.base = s;
	out.offset = 0;
	return out.base != nullptr;
}

/**
 * \brief Sound overflow-checked test for consecutive triple product x*(x+1)*(x+2) (or (x-1)*x*(x+1), etc.)
 *        being divisible by 3 in exact unsigned bitvector arithmetic (no wraparound mod 2^w).
 */
static bool isOverflowFreeUnsignedTripleMod3(const Varnode *vn, int depth, OpaqueEvalCtx &ctx, bool &out_truncated) {
	if (!vn || vn->getSize() <= 0 || vn->getSize() > 8 || !vn->isWritten() ||
		vn->getDef()->code() != CPUI_INT_MULT) {
		return false;
	}
	int4 sz = vn->getSize();
	uintb full = calc_mask(sz);
	std::vector<const Varnode *> factors;
	collectMulFactors(vn, 0, sz, factors);
	if (factors.size() < 3) {
		return false;
	}
	std::vector<SmallOffsetFactor> dec(factors.size());
	for (size_t i = 0; i < factors.size(); ++i) {
		if (!decomposeSmallOffset(factors[i], false, dec[i])) {
			return false;
		}
	}

	/* Find 3 factors with same base and consecutive offsets {k, k+1, k+2}. */
	for (size_t i = 0; i < dec.size(); ++i) {
		for (size_t j = i + 1; j < dec.size(); ++j) {
			if (!vnSame(dec[i].base, dec[j].base)) {
				continue;
			}
			for (size_t k = j + 1; k < dec.size(); ++k) {
				if (!vnSame(dec[i].base, dec[k].base)) {
					continue;
				}
				int64_t offs[3] = { dec[i].offset, dec[j].offset, dec[k].offset };
				std::sort(offs, offs + 3);
				if (offs[1] != offs[0] + 1 || offs[2] != offs[0] + 2) {
					continue;
				}
				const Varnode *base = dec[i].base;
				if (base->getSize() <= 0 || base->getSize() > 8) {
					continue;
				}
				uintb base_full = calc_mask(base->getSize());
				KnownBits kb_base = evalKnownBitsLocal(base, depth + 1, ctx, out_truncated);
				uintb umin_b = kb_base.ones & base_full;
				uintb umax_b = (~kb_base.zeros) & base_full;

				/* Underflow safety for negative offsets: either umin_b >= -offs[0],
				 * or 0 is in {offs[0], offs[1], offs[2]} so every underflowing value sets a factor to 0. */
				bool neg_safe = true;
				if (offs[0] < 0) {
					bool has_zero_off = (offs[0] == 0 || offs[1] == 0 || offs[2] == 0);
					if (!has_zero_off && umin_b < static_cast<uintb>(-offs[0])) {
						neg_safe = false;
					}
				}
				if (!neg_safe) {
					continue;
				}

				/* Upper bound check in 128-bit unsigned arithmetic against full = 2^(8*sz) - 1. */
				__uint128_t prod_max = 1;
				bool overflow = false;
				for (int m = 0; m < 3; ++m) {
					__uint128_t fm = umax_b;
					if (offs[m] > 0) {
						fm += static_cast<__uint128_t>(offs[m]);
					}
					if (fm > full) {
						overflow = true;
						break;
					}
					prod_max *= fm;
					if (prod_max > full) {
						overflow = true;
						break;
					}
				}
				/* Include any remaining 4th factor in the overflow check */
				for (size_t r = 0; !overflow && r < factors.size(); ++r) {
					if (r == i || r == j || r == k) {
						continue;
					}
					KnownBits kr = evalKnownBitsLocal(factors[r], depth + 1, ctx, out_truncated);
					__uint128_t rm = (~kr.zeros) & full;
					prod_max *= rm;
					if (prod_max > full) {
						overflow = true;
					}
				}
				if (!overflow) {
					return true;
				}
			}
		}
	}
	return false;
}

/**
 * \brief Sound overflow-checked test for consecutive triple product being divisible by 3
 *        in exact signed bitvector arithmetic (no signed overflow).
 */
static bool isOverflowFreeSignedTripleMod3(const Varnode *vn, int depth, OpaqueEvalCtx &ctx, bool &out_truncated) {
	while (vn && vn->isWritten() &&
		(vn->getDef()->code() == CPUI_COPY || vn->getDef()->code() == CPUI_CAST ||
			vn->getDef()->code() == CPUI_INT_SEXT || vn->getDef()->code() == CPUI_INT_ZEXT)) {
		vn = vn->getDef()->getIn(0);
	}
	if (!vn || vn->getSize() <= 0 || vn->getSize() > 8 || !vn->isWritten() ||
		vn->getDef()->code() != CPUI_INT_MULT) {
		return false;
	}
	int4 sz = vn->getSize();
	int bits = sz * 8;
	__int128 smin = -(static_cast<__int128>(1) << (bits - 1));
	__int128 smax = (static_cast<__int128>(1) << (bits - 1)) - 1;

	std::vector<const Varnode *> factors;
	collectMulFactors(vn, 0, sz, factors);
	if (factors.size() < 3) {
		return false;
	}
	std::vector<SmallOffsetFactor> dec(factors.size());
	for (size_t i = 0; i < factors.size(); ++i) {
		if (!decomposeSmallOffset(factors[i], true, dec[i])) {
			return false;
		}
	}

	for (size_t i = 0; i < dec.size(); ++i) {
		for (size_t j = i + 1; j < dec.size(); ++j) {
			if (!vnSame(dec[i].base, dec[j].base)) {
				continue;
			}
			for (size_t k = j + 1; k < dec.size(); ++k) {
				if (!vnSame(dec[i].base, dec[k].base)) {
					continue;
				}
				int64_t offs[3] = { dec[i].offset, dec[j].offset, dec[k].offset };
				std::sort(offs, offs + 3);
				if (offs[1] != offs[0] + 1 || offs[2] != offs[0] + 2) {
					continue;
				}
				int64_t blo = 0, bhi = 0;
				computeSignedBounds(dec[i].base, depth + 1, ctx, out_truncated, blo, bhi);
				__int128 min_val = static_cast<__int128>(blo) + offs[0];
				__int128 max_val = static_cast<__int128>(bhi) + offs[2];
				if (min_val < smin || max_val > smax) {
					continue;
				}
				__int128 max_abs = (min_val < 0 ? -min_val : min_val);
				__int128 hi_abs = (max_val < 0 ? -max_val : max_val);
				if (hi_abs > max_abs) {
					max_abs = hi_abs;
				}
				__int128 prod_bound = max_abs * max_abs;
				if (prod_bound > smax) {
					continue;
				}
				prod_bound *= max_abs;
				if (prod_bound > smax) {
					continue;
				}
				bool overflow = false;
				for (size_t r = 0; r < factors.size(); ++r) {
					if (r == i || r == j || r == k) {
						continue;
					}
					int64_t rlo = 0, rhi = 0;
					computeSignedBounds(factors[r], depth + 1, ctx, out_truncated, rlo, rhi);
					__int128 ra = (rlo < 0 ? -static_cast<__int128>(rlo) : static_cast<__int128>(rlo));
					__int128 rb = (rhi < 0 ? -static_cast<__int128>(rhi) : static_cast<__int128>(rhi));
					__int128 rm = (ra > rb) ? ra : rb;
					prod_bound *= rm;
					if (prod_bound > smax) {
						overflow = true;
						break;
					}
				}
				if (!overflow) {
					return true;
				}
			}
		}
	}
	return false;
}

/**
 * \brief Sound overflow-checked 3-bit bitmask of possible unsigned residues modulo 3
 *        (bit r set iff unsigned value of \p vn mod 3 may be r; 0x07 = TOP).
 *
 * Because 2^(8*k) == 1 (mod 3), modular wraparound changes residues mod 3; every arithmetic
 * transfer checks KnownBits bounds in 128-bit arithmetic to guarantee zero overflow.
 */
static uint8_t evalMod3Mask(const Varnode *vn, int depth, OpaqueEvalCtx &ctx, bool &out_truncated) {
	if (!vn || vn->getSize() <= 0 || vn->getSize() > 8) {
		return 0x07;
	}
	uintb full = calc_mask(vn->getSize());
	if (vn->isConstant()) {
		return static_cast<uint8_t>(1u << ((vn->getOffset() & full) % 3u));
	}
	if (!vn->isWritten()) {
		return 0x07;
	}
	if (depth > kMaxEvalDepth) {
		out_truncated = true;
		return 0x07;
	}

	auto memo_it = ctx.mod3_memo.find(vn);
	bool had_prev = (memo_it != ctx.mod3_memo.end());
	MemoEntry<uint8_t> prev_entry{};
	if (had_prev) {
		const auto &entry = memo_it->second;
		if (entry.active) {
			out_truncated = true;
			return 0x07;
		}
		if (!entry.truncated) {
			return entry.val;
		}
		if (depth >= entry.depth) {
			out_truncated = true;
			return entry.val;
		}
		prev_entry = entry;
	}

	auto &slot = ctx.mod3_memo[vn];
	slot.active = true;

	bool local_trunc = false;
	uint8_t res = 0x07;
	const PcodeOp *def = vn->getDef();
	if (def) {
		OpCode opc = def->code();
		switch (opc) {
		case CPUI_COPY:
		case CPUI_CAST:
		case CPUI_INT_ZEXT:
			res = evalMod3Mask(def->getIn(0), depth + 1, ctx, local_trunc);
			break;
		case CPUI_INT_SEXT: {
			const Varnode *in0 = def->getIn(0);
			if (in0 && in0->getSize() > 0 && in0->getSize() <= 8) {
				KnownBits kin = evalKnownBitsLocal(in0, depth + 1, ctx, local_trunc);
				uintb sign_bit = static_cast<uintb>(1ULL) << (in0->getSize() * 8 - 1);
				if (kin.zeros & sign_bit) {
					res = evalMod3Mask(in0, depth + 1, ctx, local_trunc);
				}
			}
			break;
		}
		case CPUI_PIECE: {
			const Varnode *hi_vn = def->getIn(0);
			const Varnode *lo_vn = def->getIn(1);
			if (hi_vn && lo_vn && hi_vn->getSize() > 0 && lo_vn->getSize() > 0 &&
				hi_vn->getSize() + lo_vn->getSize() == vn->getSize()) {
				/* 2^(8 * lo_size) == 1 (mod 3), and PIECE never overflows. */
				uint8_t mh = evalMod3Mask(hi_vn, depth + 1, ctx, local_trunc);
				uint8_t ml = evalMod3Mask(lo_vn, depth + 1, ctx, local_trunc);
				if (mh != 0 && ml != 0) {
					res = 0;
					for (uint8_t a = 0; a < 3; a++) {
						if (!(mh & (1u << a))) {
							continue;
						}
						for (uint8_t b = 0; b < 3; b++) {
							if (ml & (1u << b)) {
								res |= static_cast<uint8_t>(1u << ((a + b) % 3u));
							}
						}
					}
				}
			}
			break;
		}
		case CPUI_INT_ADD: {
			KnownBits ka = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
			KnownBits kb = evalKnownBitsLocal(def->getIn(1), depth + 1, ctx, local_trunc);
			__uint128_t sum_max = static_cast<__uint128_t>((~ka.zeros) & full) +
				static_cast<__uint128_t>((~kb.zeros) & full);
			if (sum_max <= full) {
				uint8_t m0 = evalMod3Mask(def->getIn(0), depth + 1, ctx, local_trunc);
				uint8_t m1 = evalMod3Mask(def->getIn(1), depth + 1, ctx, local_trunc);
				if (m0 != 0 && m1 != 0) {
					res = 0;
					for (uint8_t a = 0; a < 3; a++) {
						if (!(m0 & (1u << a))) {
							continue;
						}
						for (uint8_t b = 0; b < 3; b++) {
							if (m1 & (1u << b)) {
								res |= static_cast<uint8_t>(1u << ((a + b) % 3u));
							}
						}
					}
				}
			}
			break;
		}
		case CPUI_INT_SUB: {
			KnownBits ka = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
			KnownBits kb = evalKnownBitsLocal(def->getIn(1), depth + 1, ctx, local_trunc);
			if ((ka.ones & full) >= ((~kb.zeros) & full)) {
				uint8_t m0 = evalMod3Mask(def->getIn(0), depth + 1, ctx, local_trunc);
				uint8_t m1 = evalMod3Mask(def->getIn(1), depth + 1, ctx, local_trunc);
				if (m0 != 0 && m1 != 0) {
					res = 0;
					for (uint8_t a = 0; a < 3; a++) {
						if (!(m0 & (1u << a))) {
							continue;
						}
						for (uint8_t b = 0; b < 3; b++) {
							if (m1 & (1u << b)) {
								res |= static_cast<uint8_t>(1u << ((a + 3u - b) % 3u));
							}
						}
					}
				}
			}
			break;
		}
		case CPUI_INT_LEFT:
			if (def->getIn(1)->isConstant()) {
				uintb sh = def->getIn(1)->getOffset();
				int bits = vn->getSize() * 8;
				if (sh < static_cast<uintb>(bits)) {
					KnownBits ka = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
					__uint128_t sh_max = static_cast<__uint128_t>((~ka.zeros) & full) << sh;
					if (sh_max <= full) {
						uint8_t m = evalMod3Mask(def->getIn(0), depth + 1, ctx, local_trunc);
						uint8_t factor = (sh & 1u) ? 2u : 1u;
						if (m != 0) {
							res = 0;
							for (uint8_t a = 0; a < 3; a++) {
								if (m & (1u << a)) {
									res |= static_cast<uint8_t>(1u << ((a * factor) % 3u));
								}
							}
						}
					}
				}
			}
			break;
		case CPUI_INT_MULT: {
			if (isOverflowFreeUnsignedTripleMod3(vn, depth, ctx, local_trunc)) {
				res = 0x01;
				break;
			}
			KnownBits ka = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx, local_trunc);
			KnownBits kb = evalKnownBitsLocal(def->getIn(1), depth + 1, ctx, local_trunc);
			__uint128_t prod_max = static_cast<__uint128_t>((~ka.zeros) & full) *
				static_cast<__uint128_t>((~kb.zeros) & full);
			if (prod_max <= full) {
				uint8_t m0 = evalMod3Mask(def->getIn(0), depth + 1, ctx, local_trunc);
				uint8_t m1 = evalMod3Mask(def->getIn(1), depth + 1, ctx, local_trunc);
				if (m0 != 0 && m1 != 0) {
					uint8_t prod = 0;
					for (uint8_t a = 0; a < 3; a++) {
						if (!(m0 & (1u << a))) {
							continue;
						}
						for (uint8_t b = 0; b < 3; b++) {
							if (m1 & (1u << b)) {
								prod |= static_cast<uint8_t>(1u << ((a * b) % 3u));
							}
						}
					}
					if (vnSame(stripUnsignedValueCast(def->getIn(0)), stripUnsignedValueCast(def->getIn(1)))) {
						uint8_t sq = 0;
						for (uint8_t a = 0; a < 3; a++) {
							if (m0 & (1u << a)) {
								sq |= static_cast<uint8_t>(1u << ((a * a) % 3u));
							}
						}
						prod &= sq;
					}
					if (prod != 0) {
						res = prod;
					}
				}
			}
			break;
		}
		case CPUI_INT_REM:
			if (def->getIn(1)->isConstant()) {
				uintb d = def->getIn(1)->getOffset() & full;
				if (d == 3 || d == 6 || d == 12 || d == 24) {
					uint8_t m = evalMod3Mask(def->getIn(0), depth + 1, ctx, local_trunc);
					if (m != 0) {
						if (d == 3) {
							res = m;
						} else if (m == 0x01) {
							res = 0x01;
						}
					}
				}
			}
			break;
		case CPUI_INT_SREM:
			if (def->getIn(1)->isConstant()) {
				uintb d = def->getIn(1)->getOffset() & full;
				if (d == 3 || d == 6 || d == 12 || d == 24) {
					const Varnode *in0 = def->getIn(0);
					if (in0 && in0->getSize() > 0 && in0->getSize() <= 8) {
						KnownBits kin = evalKnownBitsLocal(in0, depth + 1, ctx, local_trunc);
						uintb sign_bit = static_cast<uintb>(1ULL) << (in0->getSize() * 8 - 1);
						if (kin.zeros & sign_bit) {
							uint8_t m = evalMod3Mask(in0, depth + 1, ctx, local_trunc);
							if (m != 0) {
								if (d == 3) {
									res = m;
								} else if (m == 0x01) {
									res = 0x01;
								}
							}
						} else if (isOverflowFreeSignedTripleMod3(in0, depth + 1, ctx, local_trunc)) {
							res = 0x01;
						}
					}
				}
			}
			break;
		default:
			break;
		}
	}

	if (res == 0) {
		res = 0x07;
	}
	auto &final_slot = ctx.mod3_memo[vn];
	if (!had_prev || !local_trunc || depth < prev_entry.depth) {
		final_slot.val = res;
		final_slot.depth = depth;
		final_slot.truncated = local_trunc;
	} else {
		final_slot = prev_entry;
	}
	final_slot.active = false;
	if (local_trunc) {
		out_truncated = true;
	}
	return res;
}

/**
 * \brief Compute the bitmask of reachable values v in [0, d-1] for a remainder modulo d (d | 24),
 *        combining mod-8 and overflow-checked mod-3 via CRT. Returns 0 if not an exact CRT rem.
 */
static uint32_t evalCrtRemPossibleMask(const Varnode *vn, int depth, OpaqueEvalCtx &ctx,
	bool &out_truncated, uintb &divisor_out) {
	if (!vn || vn->getSize() <= 0 || vn->getSize() > 8) {
		return 0;
	}
	/* Unwrap widening/narrowing casts around x86 div/idiv results (e.g. SUBPIECE(INT_REM(ZEXT(x), 3), 0)). */
	const Varnode *cur = vn;
	for (int i = 0; i < 4 && cur && cur->isWritten(); ++i) {
		const PcodeOp *def = cur->getDef();
		OpCode opc = def->code();
		if (opc == CPUI_COPY || opc == CPUI_CAST || opc == CPUI_INT_ZEXT) {
			cur = def->getIn(0);
			continue;
		}
		if (opc == CPUI_SUBPIECE && def->getIn(1)->isConstant() && def->getIn(1)->getOffset() == 0) {
			cur = def->getIn(0);
			continue;
		}
		break;
	}
	if (!cur || !cur->isWritten()) {
		return 0;
	}
	const PcodeOp *def = cur->getDef();
	OpCode opc = def->code();
	if ((opc != CPUI_INT_REM && opc != CPUI_INT_SREM) || !def->getIn(1)->isConstant()) {
		return 0;
	}
	uintb d = def->getIn(1)->getOffset() & calc_mask(cur->getSize());
	if (d != 2 && d != 3 && d != 4 && d != 6 && d != 8 && d != 12 && d != 24) {
		return 0;
	}
	if (d > calc_mask(vn->getSize())) {
		return 0;
	}
	const Varnode *in0 = def->getIn(0);
	if (!in0 || in0->getSize() <= 0 || in0->getSize() > 8) {
		return 0;
	}
	uint8_t m8 = evalMod8Mask(in0, depth + 1, ctx, out_truncated);
	uint8_t m3 = evalMod3Mask(in0, depth + 1, ctx, out_truncated);
	if (m8 == 0 || m3 == 0) {
		return 0;
	}
	uint8_t g8 = (d % 8 == 0) ? 8 : ((d % 4 == 0) ? 4 : ((d % 2 == 0) ? 2 : 1));
	uint8_t g3 = (d % 3 == 0) ? 3 : 1;

	if (opc == CPUI_INT_SREM) {
		KnownBits kin = evalKnownBitsLocal(in0, depth + 1, ctx, out_truncated);
		uintb sign_bit = static_cast<uintb>(1ULL) << (in0->getSize() * 8 - 1);
		bool nonneg = (kin.zeros & sign_bit) != 0;
		if (!nonneg) {
			/* Signed remainder can be negative unless in0 is proven an exact multiple of d. */
			bool div_g8 = (g8 == 1);
			if (!div_g8) {
				div_g8 = true;
				for (uint8_t r = 0; r < 8; r++) {
					if ((m8 & (1u << r)) && (r % g8) != 0) {
						div_g8 = false;
						break;
					}
				}
			}
			bool div_g3 = (g3 == 1) || isOverflowFreeSignedTripleMod3(in0, depth + 1, ctx, out_truncated);
			if (div_g8 && div_g3) {
				divisor_out = d;
				return 1u; /* exactly 0 */
			}
			return 0;
		}
	}

	uint32_t possible = 0;
	for (uint32_t v = 0; v < d; ++v) {
		bool ok8 = (g8 == 1);
		if (!ok8) {
			for (uint8_t r = 0; r < 8; r++) {
				if ((m8 & (1u << r)) && (r % g8) == (v % g8)) {
					ok8 = true;
					break;
				}
			}
		}
		bool ok3 = (g3 == 1) || ((m3 & (1u << (v % 3u))) != 0);
		if (ok8 && ok3) {
			possible |= (1u << v);
		}
	}
	if (possible == 0) {
		return 0;
	}
	divisor_out = d;
	return possible;
}

/**
 * \brief Decompose vn = base + offset (mod 2^w) over up to 2 levels of ADD/SUB with constant.
 */
static void decomposeAddConst(const Varnode *vn, uintb full, const Varnode *&base_out, uintb &off_out) {
	base_out = vn;
	off_out = 0;
	for (int step = 0; step < 2 && base_out && base_out->isWritten(); ++step) {
		const PcodeOp *def = base_out->getDef();
		OpCode opc = def->code();
		if (opc == CPUI_COPY || opc == CPUI_CAST) {
			if (def->getIn(0)->getSize() == base_out->getSize()) {
				base_out = def->getIn(0);
				continue;
			}
		} else if (opc == CPUI_INT_ADD) {
			const Varnode *i0 = def->getIn(0);
			const Varnode *i1 = def->getIn(1);
			if (i1->isConstant()) {
				off_out = (off_out + i1->getOffset()) & full;
				base_out = i0;
				continue;
			}
			if (i0->isConstant()) {
				off_out = (off_out + i0->getOffset()) & full;
				base_out = i1;
				continue;
			}
		} else if (opc == CPUI_INT_SUB && def->getIn(1)->isConstant()) {
			off_out = (off_out - def->getIn(1)->getOffset()) & full;
			base_out = def->getIn(0);
			continue;
		}
		break;
	}
}

static bool matchXorNonZeroConst(const Varnode *a, const Varnode *b, uintb full) {
	if (!a || !b || !b->isWritten() || b->getDef()->code() != CPUI_INT_XOR) {
		return false;
	}
	const PcodeOp *def = b->getDef();
	const Varnode *i0 = def->getIn(0);
	const Varnode *i1 = def->getIn(1);
	if (i1->isConstant() && (i1->getOffset() & full) != 0 && vnSame(a, i0)) {
		return true;
	}
	if (i0->isConstant() && (i0->getOffset() & full) != 0 && vnSame(a, i1)) {
		return true;
	}
	return false;
}

static const Varnode *unwrapBoolCast(const Varnode *vn) {
	for (int steps = 0; vn && steps < 8; ++steps) {
		if (!vn->isWritten()) {
			break;
		}
		const PcodeOp *def = vn->getDef();
		OpCode opc = def->code();
		if (opc != CPUI_COPY && opc != CPUI_CAST) {
			break;
		}
		const Varnode *in0 = def->getIn(0);
		if (!in0 || in0->getSize() != vn->getSize()) {
			break;
		}
		vn = in0;
	}
	return vn;
}

static bool isCanonicalBool(const Varnode *vn) {
	vn = unwrapBoolCast(vn);
	if (!vn || vn->getSize() != 1) {
		return false;
	}
	if (vn->isConstant()) {
		return vn->getOffset() <= 1;
	}
	if (!vn->isWritten()) {
		return false;
	}
	switch (vn->getDef()->code()) {
	case CPUI_INT_EQUAL:
	case CPUI_INT_NOTEQUAL:
	case CPUI_INT_LESS:
	case CPUI_INT_LESSEQUAL:
	case CPUI_INT_SLESS:
	case CPUI_INT_SLESSEQUAL:
	case CPUI_INT_CARRY:
	case CPUI_INT_SCARRY:
	case CPUI_INT_SBORROW:
	case CPUI_FLOAT_EQUAL:
	case CPUI_FLOAT_NOTEQUAL:
	case CPUI_FLOAT_LESS:
	case CPUI_FLOAT_LESSEQUAL:
	case CPUI_FLOAT_NAN:
	case CPUI_BOOL_NEGATE:
	case CPUI_BOOL_AND:
	case CPUI_BOOL_OR:
	case CPUI_BOOL_XOR:
		return true;
	default:
		return false;
	}
}

static bool isSsaOrConst(const Varnode *vn) {
	return vn && (vn->isConstant() || vn->isWritten() || vn->isInput());
}

static bool ssaVnSame(const Varnode *a, const Varnode *b, int depth = 0) {
	if (depth > 4 || !isSsaOrConst(a) || !isSsaOrConst(b)) {
		return false;
	}
	if (a == b) {
		return true;
	}
	if (a->getSize() != b->getSize()) {
		return false;
	}
	if (a->isConstant() && b->isConstant()) {
		return a->getOffset() == b->getOffset();
	}
	if (!a->isWritten() || !b->isWritten()) {
		return false;
	}
	const PcodeOp *da = a->getDef();
	const PcodeOp *db = b->getDef();
	if (!da || !db) {
		return false;
	}
	if (da->isCseMatch(db)) {
		return true;
	}
	if (da->code() != db->code() || da->numInput() != db->numInput()) {
		return false;
	}
	OpCode opc = da->code();
	if (opc == CPUI_COPY || opc == CPUI_CAST) {
		return ssaVnSame(da->getIn(0), db->getIn(0), depth + 1);
	}
	if ((da->getEvalType() & (PcodeOp::unary | PcodeOp::binary)) == 0 &&
		opc != CPUI_PTRSUB) {
		return false;
	}
	bool all_eq = true;
	for (int4 i = 0; i < da->numInput(); ++i) {
		if (!ssaVnSame(da->getIn(i), db->getIn(i), depth + 1)) {
			all_eq = false;
			break;
		}
	}
	if (all_eq) {
		return true;
	}
	if (da->numInput() == 2 &&
		(opc == CPUI_INT_EQUAL || opc == CPUI_INT_NOTEQUAL || opc == CPUI_INT_ADD ||
			opc == CPUI_INT_MULT || opc == CPUI_INT_AND || opc == CPUI_INT_OR ||
			opc == CPUI_INT_XOR || opc == CPUI_BOOL_AND || opc == CPUI_BOOL_OR ||
			opc == CPUI_BOOL_XOR)) {
		return ssaVnSame(da->getIn(0), db->getIn(1), depth + 1) &&
			ssaVnSame(da->getIn(1), db->getIn(0), depth + 1);
	}
	return false;
}

static const Varnode *peelBoolNegate(const Varnode *vn, bool &flipped) {
	flipped = false;
	for (int steps = 0; vn && steps < 8; ++steps) {
		vn = unwrapBoolCast(vn);
		if (!vn || !vn->isWritten()) {
			break;
		}
		const PcodeOp *def = vn->getDef();
		if (def->code() != CPUI_BOOL_NEGATE) {
			break;
		}
		const Varnode *inner = def->getIn(0);
		if (!isCanonicalBool(inner)) {
			break;
		}
		flipped = !flipped;
		vn = inner;
	}
	return unwrapBoolCast(vn);
}

static bool rawBoolSame(const Varnode *a, const Varnode *b) {
	if (!isSsaOrConst(a) || !isSsaOrConst(b)) {
		return false;
	}
	return ssaVnSame(a, b, 0);
}

static bool rawBoolOpposite(const Varnode *a, const Varnode *b) {
	if (!isSsaOrConst(a) || !isSsaOrConst(b) || !a->isWritten() || !b->isWritten()) {
		return false;
	}
	const PcodeOp *da = a->getDef();
	const PcodeOp *db = b->getDef();
	OpCode oa = da->code();
	OpCode ob = db->code();
	if ((oa == CPUI_INT_EQUAL && ob == CPUI_INT_NOTEQUAL) ||
		(oa == CPUI_INT_NOTEQUAL && ob == CPUI_INT_EQUAL)) {
		const Varnode *a0 = da->getIn(0), *a1 = da->getIn(1);
		const Varnode *b0 = db->getIn(0), *b1 = db->getIn(1);
		return (ssaVnSame(a0, b0) && ssaVnSame(a1, b1)) ||
			(ssaVnSame(a0, b1) && ssaVnSame(a1, b0));
	}
	if ((oa == CPUI_INT_LESS && ob == CPUI_INT_LESSEQUAL) ||
		(oa == CPUI_INT_LESSEQUAL && ob == CPUI_INT_LESS) ||
		(oa == CPUI_INT_SLESS && ob == CPUI_INT_SLESSEQUAL) ||
		(oa == CPUI_INT_SLESSEQUAL && ob == CPUI_INT_SLESS)) {
		const Varnode *a0 = da->getIn(0), *a1 = da->getIn(1);
		const Varnode *b0 = db->getIn(0), *b1 = db->getIn(1);
		return ssaVnSame(a0, b1) && ssaVnSame(a1, b0);
	}
	return false;
}

static bool boolVnSame(const Varnode *a, const Varnode *b) {
	bool fa = false, fb = false;
	a = peelBoolNegate(a, fa);
	b = peelBoolNegate(b, fb);
	if (!isSsaOrConst(a) || !isSsaOrConst(b)) {
		return false;
	}
	return (fa == fb) ? rawBoolSame(a, b) : rawBoolOpposite(a, b);
}

static bool isComplementaryBool(const Varnode *a, const Varnode *b) {
	bool fa = false, fb = false;
	a = peelBoolNegate(a, fa);
	b = peelBoolNegate(b, fb);
	if (!isSsaOrConst(a) || !isSsaOrConst(b)) {
		return false;
	}
	return (fa != fb) ? rawBoolSame(a, b) : rawBoolOpposite(a, b);
}

static bool extractVarConstCmp(const Varnode *vn, OpCode target_opc, const Varnode *&var_out, uintb &const_out) {
	vn = unwrapBoolCast(vn);
	if (!vn || !vn->isWritten()) {
		return false;
	}
	const PcodeOp *def = vn->getDef();
	if (def->code() != target_opc) {
		return false;
	}
	const Varnode *in0 = def->getIn(0);
	const Varnode *in1 = def->getIn(1);
	if (!in0 || !in1 || in0->getSize() <= 0 || in0->getSize() > 8 || in0->getSize() != in1->getSize()) {
		return false;
	}
	uintb full = calc_mask(in0->getSize());
	if (in1->isConstant() && !in0->isConstant() && isSsaOrConst(in0)) {
		var_out = in0;
		const_out = in1->getOffset() & full;
		return true;
	}
	if (in0->isConstant() && !in1->isConstant() && isSsaOrConst(in1)) {
		var_out = in1;
		const_out = in0->getOffset() & full;
		return true;
	}
	return false;
}

static bool isDisjointConstEq(const Varnode *a, const Varnode *b, OpCode target_opc) {
	const Varnode *va = nullptr, *vb = nullptr;
	uintb ca = 0, cb = 0;
	if (!extractVarConstCmp(a, target_opc, va, ca) ||
		!extractVarConstCmp(b, target_opc, vb, cb)) {
		return false;
	}
	return va->getSize() == vb->getSize() && ssaVnSame(va, vb) && ca != cb;
}

static bool evalConstBool(const Varnode *vn, bool &out_val, int depth, OpaqueEvalCtx &ctx) {
	if (!vn || depth > kMaxEvalDepth) {
		return false;
	}
	if (vn->isConstant()) {
		out_val = (vn->getOffset() != 0);
		return true;
	}
	if (!vn->isWritten()) {
		return false;
	}
	const PcodeOp *def = vn->getDef();
	OpCode opc = def->code();
	bool dummy_trunc = false;

	switch (opc) {
	case CPUI_COPY:
	case CPUI_CAST:
		return evalConstBool(def->getIn(0), out_val, depth + 1, ctx);
	case CPUI_BOOL_NEGATE: {
		bool inner = false;
		if (evalConstBool(def->getIn(0), inner, depth + 1, ctx)) {
			out_val = !inner;
			return true;
		}
		return false;
	}
	case CPUI_BOOL_AND:
	case CPUI_BOOL_OR:
	case CPUI_BOOL_XOR: {
		const Varnode *in0 = def->getIn(0);
		const Varnode *in1 = def->getIn(1);
		bool v0 = false, v1 = false;
		bool k0 = evalConstBool(in0, v0, depth + 1, ctx);
		bool k1 = evalConstBool(in1, v1, depth + 1, ctx);
		if (opc == CPUI_BOOL_AND) {
			if ((k0 && !v0) || (k1 && !v1)) {
				out_val = false;
				return true;
			}
			if (k0 && k1) {
				out_val = v0 && v1;
				return true;
			}
			if (isComplementaryBool(in0, in1) || isDisjointConstEq(in0, in1, CPUI_INT_EQUAL)) {
				out_val = false;
				return true;
			}
		} else if (opc == CPUI_BOOL_OR) {
			if ((k0 && v0) || (k1 && v1)) {
				out_val = true;
				return true;
			}
			if (k0 && k1) {
				out_val = v0 || v1;
				return true;
			}
			if (isComplementaryBool(in0, in1) || isDisjointConstEq(in0, in1, CPUI_INT_NOTEQUAL)) {
				out_val = true;
				return true;
			}
		} else {
			if (k0 && k1) {
				out_val = (v0 != v1);
				return true;
			}
			if (boolVnSame(in0, in1)) {
				out_val = false;
				return true;
			}
			if (isComplementaryBool(in0, in1)) {
				out_val = true;
				return true;
			}
		}
		return false;
	}
	case CPUI_INT_EQUAL:
	case CPUI_INT_NOTEQUAL: {
		const Varnode *a = def->getIn(0);
		const Varnode *b = def->getIn(1);
		bool is_eq = (opc == CPUI_INT_EQUAL);
		if (vnSame(a, b)) {
			out_val = is_eq;
			return true;
		}
		if (a->getSize() > 0 && a->getSize() <= 8 && a->getSize() == b->getSize()) {
			uintb full = calc_mask(a->getSize());

			/* Relational identity: a + c1 == a + c2 (iff c1 == c2 mod 2^w), and a == a ^ c (c != 0) */
			const Varnode *ba = nullptr, *bb_v = nullptr;
			uintb oa = 0, ob = 0;
			decomposeAddConst(a, full, ba, oa);
			decomposeAddConst(b, full, bb_v, ob);
			if (vnSame(ba, bb_v)) {
				out_val = is_eq ? (oa == ob) : (oa != ob);
				return true;
			}
			if (matchXorNonZeroConst(a, b, full) || matchXorNonZeroConst(b, a, full)) {
				out_val = !is_eq;
				return true;
			}

			KnownBits ka = evalKnownBitsLocal(a, depth + 1, ctx, dummy_trunc);
			KnownBits kb = evalKnownBitsLocal(b, depth + 1, ctx, dummy_trunc);
			/* Bit-level disjointness: a bit proven 1 in one and 0 in the other */
			if (((ka.ones & kb.zeros) != 0) || ((ka.zeros & kb.ones) != 0)) {
				out_val = !is_eq;
				return true;
			}
			/* Both sides completely concrete */
			bool a_concrete = (((ka.zeros | ka.ones) & full) == full);
			bool b_concrete = (((kb.zeros | kb.ones) & full) == full);
			if (a_concrete && b_concrete) {
				out_val = is_eq ? (ka.ones == kb.ones) : (ka.ones != kb.ones);
				return true;
			}

			/* Exact CRT remainder reasoning (handles REM/SREM mod 2,3,4,6,8,12,24) */
			uintb da = 0, db = 0;
			uint32_t ra = evalCrtRemPossibleMask(a, depth + 1, ctx, dummy_trunc, da);
			uint32_t rb = evalCrtRemPossibleMask(b, depth + 1, ctx, dummy_trunc, db);
			if (ra != 0 && b_concrete) {
				uintb bv = kb.ones & full;
				if (bv >= da || ((ra & (1u << bv)) == 0)) {
					out_val = !is_eq;
					return true;
				}
				if (ra == (1u << bv)) {
					out_val = is_eq;
					return true;
				}
			}
			if (rb != 0 && a_concrete) {
				uintb av = ka.ones & full;
				if (av >= db || ((rb & (1u << av)) == 0)) {
					out_val = !is_eq;
					return true;
				}
				if (rb == (1u << av)) {
					out_val = is_eq;
					return true;
				}
			}
			if (ra != 0 && rb != 0) {
				if ((ra & rb) == 0) {
					out_val = !is_eq;
					return true;
				}
				if (ra == rb && (ra & (ra - 1)) == 0) {
					out_val = is_eq;
					return true;
				}
			}

			/* Mod-8 residue lattice disjointness & bounded singleton equality */
			uint8_t m8a = evalMod8Mask(a, depth + 1, ctx, dummy_trunc);
			uint8_t m8b = evalMod8Mask(b, depth + 1, ctx, dummy_trunc);
			if (m8a && m8b && (m8a & m8b) == 0) {
				out_val = !is_eq;
				return true;
			}
			uintb nzm_a = (~ka.zeros) & full;
			uintb nzm_b = (~kb.zeros) & full;
			if (m8a && m8a == m8b && (m8a & (m8a - 1)) == 0 &&
				(nzm_a & ~static_cast<uintb>(7u)) == 0 &&
				(nzm_b & ~static_cast<uintb>(7u)) == 0) {
				out_val = is_eq;
				return true;
			}

			/* Overflow-checked mod-3 residue lattice disjointness */
			uint8_t m3a = evalMod3Mask(a, depth + 1, ctx, dummy_trunc);
			uint8_t m3b = evalMod3Mask(b, depth + 1, ctx, dummy_trunc);
			if (m3a && m3b && (m3a & m3b) == 0) {
				out_val = !is_eq;
				return true;
			}
		}
		return false;
	}
	case CPUI_INT_LESS:
	case CPUI_INT_LESSEQUAL: {
		const Varnode *a = def->getIn(0);
		const Varnode *b = def->getIn(1);
		bool inclusive = (opc == CPUI_INT_LESSEQUAL);
		if (vnSame(a, b)) {
			out_val = inclusive;
			return true;
		}
		if (a->getSize() <= 0 || a->getSize() > 8 || a->getSize() != b->getSize()) {
			return false;
		}
		uintb full = calc_mask(a->getSize());
		KnownBits ka = evalKnownBitsLocal(a, depth + 1, ctx, dummy_trunc);
		KnownBits kb = evalKnownBitsLocal(b, depth + 1, ctx, dummy_trunc);
		uintb min_a = ka.ones & full;
		uintb max_a = (~ka.zeros) & full;
		uintb min_b = kb.ones & full;
		uintb max_b = (~kb.zeros) & full;
		if (inclusive ? (max_a <= min_b) : (max_a < min_b)) {
			out_val = true;
			return true;
		}
		if (inclusive ? (min_a > max_b) : (min_a >= max_b)) {
			out_val = false;
			return true;
		}
		return false;
	}
	case CPUI_INT_SLESS:
	case CPUI_INT_SLESSEQUAL: {
		const Varnode *a = def->getIn(0);
		const Varnode *b = def->getIn(1);
		bool inclusive = (opc == CPUI_INT_SLESSEQUAL);
		if (vnSame(a, b)) {
			out_val = inclusive;
			return true;
		}
		if (a->getSize() <= 0 || a->getSize() > 8 || a->getSize() != b->getSize()) {
			return false;
		}
		int64_t a_lo = 0, a_hi = 0, b_lo = 0, b_hi = 0;
		computeSignedBounds(a, depth + 1, ctx, dummy_trunc, a_lo, a_hi);
		computeSignedBounds(b, depth + 1, ctx, dummy_trunc, b_lo, b_hi);
		if (inclusive ? (a_hi <= b_lo) : (a_hi < b_lo)) {
			out_val = true;
			return true;
		}
		if (inclusive ? (a_lo > b_hi) : (a_lo >= b_hi)) {
			out_val = false;
			return true;
		}
		return false;
	}
	case CPUI_INT_CARRY: {
		const Varnode *a = def->getIn(0);
		const Varnode *b = def->getIn(1);
		if (a->getSize() <= 0 || a->getSize() > 8 || a->getSize() != b->getSize()) {
			return false;
		}
		uintb full = calc_mask(a->getSize());
		KnownBits ka = evalKnownBitsLocal(a, depth + 1, ctx, dummy_trunc);
		KnownBits kb = evalKnownBitsLocal(b, depth + 1, ctx, dummy_trunc);
		__uint128_t min_sum = static_cast<__uint128_t>(ka.ones & full) +
			static_cast<__uint128_t>(kb.ones & full);
		__uint128_t max_sum = static_cast<__uint128_t>((~ka.zeros) & full) +
			static_cast<__uint128_t>((~kb.zeros) & full);
		if (max_sum <= full) {
			out_val = false;
			return true;
		}
		if (min_sum > full) {
			out_val = true;
			return true;
		}
		return false;
	}
	case CPUI_INT_SCARRY:
	case CPUI_INT_SBORROW: {
		const Varnode *a = def->getIn(0);
		const Varnode *b = def->getIn(1);
		if (a->getSize() <= 0 || a->getSize() > 8 || a->getSize() != b->getSize()) {
			return false;
		}
		if (opc == CPUI_INT_SBORROW && vnSame(a, b)) {
			out_val = false;
			return true;
		}
		int bits = a->getSize() * 8;
		__int128 smin = -(static_cast<__int128>(1) << (bits - 1));
		__int128 smax = (static_cast<__int128>(1) << (bits - 1)) - 1;
		int64_t a_lo = 0, a_hi = 0, b_lo = 0, b_hi = 0;
		computeSignedBounds(a, depth + 1, ctx, dummy_trunc, a_lo, a_hi);
		computeSignedBounds(b, depth + 1, ctx, dummy_trunc, b_lo, b_hi);
		__int128 res_lo = (opc == CPUI_INT_SCARRY)
			? (static_cast<__int128>(a_lo) + b_lo)
			: (static_cast<__int128>(a_lo) - b_hi);
		__int128 res_hi = (opc == CPUI_INT_SCARRY)
			? (static_cast<__int128>(a_hi) + b_hi)
			: (static_cast<__int128>(a_hi) - b_lo);
		if (res_lo >= smin && res_hi <= smax) {
			out_val = false;
			return true;
		}
		if (res_lo > smax || res_hi < smin) {
			out_val = true;
			return true;
		}
		return false;
	}
	default:
		break;
	}

	/* Direct 1-byte KnownBits fallback for non-comparison boolean conditions (e.g. (x | 1) & 1). */
	if (vn->getSize() == 1) {
		KnownBits kb = evalKnownBitsLocal(vn, depth + 1, ctx, dummy_trunc);
		if ((kb.ones & 0xffu) != 0) {
			out_val = true;
			return true;
		}
		if ((kb.zeros & 0xffu) == 0xffu) {
			out_val = false;
			return true;
		}
	}
	return false;
}

static bool evalByDomPredConstraint(const Varnode *cond, const Varnode *pred_cond, bool pred_val,
	bool &out_val, int depth) {
	if (depth > 2) {
		return false;
	}
	cond = unwrapBoolCast(cond);
	pred_cond = unwrapBoolCast(pred_cond);
	if (!isSsaOrConst(cond) || !isSsaOrConst(pred_cond)) {
		return false;
	}
	if (boolVnSame(cond, pred_cond)) {
		out_val = pred_val;
		return true;
	}
	if (isComplementaryBool(cond, pred_cond)) {
		out_val = !pred_val;
		return true;
	}
	if (pred_val && isDisjointConstEq(cond, pred_cond, CPUI_INT_EQUAL)) {
		out_val = false;
		return true;
	}
	if (!pred_val && isDisjointConstEq(cond, pred_cond, CPUI_INT_NOTEQUAL)) {
		out_val = true;
		return true;
	}
	if (pred_cond->isWritten()) {
		const PcodeOp *pdef = pred_cond->getDef();
		OpCode popc = pdef->code();
		if (popc == CPUI_BOOL_NEGATE && isCanonicalBool(pdef->getIn(0))) {
			return evalByDomPredConstraint(cond, pdef->getIn(0), !pred_val, out_val, depth + 1);
		}
		if (pred_val && popc == CPUI_BOOL_AND) {
			return evalByDomPredConstraint(cond, pdef->getIn(0), true, out_val, depth + 1) ||
				evalByDomPredConstraint(cond, pdef->getIn(1), true, out_val, depth + 1);
		}
		if (!pred_val && popc == CPUI_BOOL_OR) {
			return evalByDomPredConstraint(cond, pdef->getIn(0), false, out_val, depth + 1) ||
				evalByDomPredConstraint(cond, pdef->getIn(1), false, out_val, depth + 1);
		}
	}
	if (cond->isWritten()) {
		const PcodeOp *cdef = cond->getDef();
		OpCode copc = cdef->code();
		if (copc == CPUI_BOOL_AND) {
			bool sub = false;
			if ((evalByDomPredConstraint(cdef->getIn(0), pred_cond, pred_val, sub, depth + 1) && !sub) ||
				(evalByDomPredConstraint(cdef->getIn(1), pred_cond, pred_val, sub, depth + 1) && !sub)) {
				out_val = false;
				return true;
			}
		} else if (copc == CPUI_BOOL_OR) {
			bool sub = false;
			if ((evalByDomPredConstraint(cdef->getIn(0), pred_cond, pred_val, sub, depth + 1) && sub) ||
				(evalByDomPredConstraint(cdef->getIn(1), pred_cond, pred_val, sub, depth + 1) && sub)) {
				out_val = true;
				return true;
			}
		}
	}
	return false;
}

static bool evalDomBranchCond(const BlockBasic *bb, const Varnode *cond, bool &out_val) {
	const FlowBlock *cur = bb;
	for (int hops = 0; hops < 16 && cur && !cur->isEntryPoint(); ++hops) {
		const FlowBlock *dom = cur->getImmedDom();
		if (!dom || dom == cur) {
			break;
		}
		if (cur->sizeIn() == 1 && cur->getIn(0) == dom && dom->getType() == FlowBlock::t_basic) {
			const auto *pred = static_cast<const BlockBasic *>(dom);
			if (pred->sizeOut() == 2 && pred->getOut(0) != pred->getOut(1)) {
				const PcodeOp *pbr = pred->lastOp();
				if (pbr && pbr->code() == CPUI_CBRANCH) {
					int4 slot = cur->getInRevIndex(0);
					bool pred_val = ((slot == 1) != pbr->isBooleanFlip());
					if (evalByDomPredConstraint(cond, pbr->getIn(1), pred_val, out_val, 0)) {
						return true;
					}
				}
			}
		}
		cur = dom;
	}
	return false;
}

/**
 * \brief Hoist any CPUI_MULTIEQUAL ops sitting behind non-MULTIEQUAL ops back to block start.
 *
 * Upstream Ghidra's ActionStackPtrFlow::analyzeExtraPop() and ActionMultiCse::apply()
 * mutate leading CPUI_MULTIEQUAL ops into CPUI_INT_ADD / CPUI_COPY in-place without
 * reinserting them after remaining CPUI_MULTIEQUAL ops. Funcdata::branchRemoveInternal()
 * stops at the first non-MULTIEQUAL, leaving subsequent MULTIEQUAL ops with stale input
 * counts and triggering "Splicing block with MULTIEQUAL" or Merge::trimOpInput OOB reads.
 */
static void normalizeBlockMultiequals(Funcdata &data) {
	const BlockGraph &graph(data.getBasicBlocks());
	std::vector<PcodeOp *> misplaced;
	for (int4 i = 0; i < graph.getSize(); ++i) {
		auto *bl = static_cast<BlockBasic *>(graph.getBlock(i));
		if (!bl || bl->sizeIn() < 2) {
			continue;
		}
		misplaced.clear();
		bool seen_non_multi = false;
		for (auto iter = bl->beginOp(); iter != bl->endOp(); ++iter) {
			PcodeOp *op = *iter;
			if (op->code() == CPUI_MULTIEQUAL) {
				if (seen_non_multi) {
					misplaced.push_back(op);
				}
			} else {
				seen_non_multi = true;
			}
		}
		for (auto rit = misplaced.rbegin(); rit != misplaced.rend(); ++rit) {
			data.opUninsert(*rit);
			data.opInsertBegin(*rit, bl);
		}
	}
}

} // namespace

int4 ActionDeobfOpaque::apply(Funcdata &data) {
	if (total_rewrites >= max_rewrites || data.isJumptableRecoveryOn()) {
		return 0;
	}
	const BlockGraph &graph(data.getBasicBlocks());
	OpaqueEvalCtx ctx;
	bool normalized_multiequals = false;
	for (int4 i = 0; i < graph.getSize() && total_rewrites < max_rewrites; ++i) {
		auto *bb = static_cast<BlockBasic *>(graph.getBlock(i));
		if (!bb || bb->sizeOut() != 2) {
			continue;
		}
		/* Skip unreachable blocks/cycles so dead CFG islands never consume the rewrite budget. */
		if (!bb->isEntryPoint() && (bb->sizeIn() == 0 || !bb->getImmedDom())) {
			continue;
		}
		auto *out0 = static_cast<BlockBasic *>(bb->getOut(0));
		auto *out1 = static_cast<BlockBasic *>(bb->getOut(1));
		/* Never remove a branch when both edges target the same block (preserves live MULTIEQUAL slots). */
		if (!out0 || !out1 || out0 == out1) {
			continue;
		}
		/* Never prune a bounds guard directly protecting a switch/indirect jump. */
		if ((out0->lastOp() && out0->lastOp()->code() == CPUI_BRANCHIND) ||
			(out1->lastOp() && out1->lastOp()->code() == CPUI_BRANCHIND)) {
			continue;
		}
		PcodeOp *cbranch = bb->lastOp();
		if (!cbranch || cbranch->code() != CPUI_CBRANCH) {
			continue;
		}
		Varnode *cond = cbranch->getIn(1);
		if (!cond || cond->isConstant()) {
			continue;
		}
		bool proven = false;
		if (!evalConstBool(cond, proven, 0, ctx) && !evalDomBranchCond(bb, cond, proven)) {
			continue;
		}
		if (!normalized_multiequals) {
			normalizeBlockMultiequals(data);
			normalized_multiequals = true;
		}
		int4 dead_slot = (proven != cbranch->isBooleanFlip()) ? 0 : 1;
		data.removeBranch(bb, dead_slot);
		ctx.clear();
		count += 1;
		total_rewrites += 1;
	}
	return 0;
}

} // namespace rz_ghidra_deobf
