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

#include <cstdint>
#include <unordered_map>

using namespace ghidra;

namespace rz_ghidra_deobf {

namespace {

constexpr int kMaxEvalDepth = 12;

struct KnownBits {
	uintb zeros = 0; ///< Bits proven to be 0 (within width mask)
	uintb ones = 0;  ///< Bits proven to be 1 (within width mask)
};

struct OpaqueEvalCtx {
	std::unordered_map<const Varnode *, KnownBits> kb_memo;
	std::unordered_map<const Varnode *, uint8_t> mod4_memo;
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
	return false;
}

static const Varnode *stripLowPreservingCast(const Varnode *vn) {
	for (int i = 0; i < 4 && vn && vn->isWritten(); i++) {
		const PcodeOp *def = vn->getDef();
		OpCode opc = def->code();
		if (opc == CPUI_COPY || opc == CPUI_INT_ZEXT || opc == CPUI_INT_SEXT) {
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

static bool isConsecutivePair(const Varnode *a, const Varnode *b) {
	/* Matches x and (x +/- 1), including Ghidra's canonical (x + 0xff..ff) for x - 1 */
	auto matchesPlusMinus1 = [](const Varnode *base, const Varnode *other) -> bool {
		if (!other || !other->isWritten() || other->getSize() <= 0 || other->getSize() > 8) {
			return false;
		}
		const PcodeOp *def = other->getDef();
		uintb mask = calc_mask(other->getSize());
		if (def->code() == CPUI_INT_ADD) {
			const Varnode *i0 = def->getIn(0);
			const Varnode *i1 = def->getIn(1);
			const Varnode *var_in = nullptr;
			uintb c = 0;
			if (i1->isConstant()) {
				var_in = i0;
				c = i1->getOffset() & mask;
			} else if (i0->isConstant()) {
				var_in = i1;
				c = i0->getOffset() & mask;
			} else {
				return false;
			}
			if (c != 1 && c != mask) {
				return false;
			}
			return vnSame(stripLowPreservingCast(base), stripLowPreservingCast(var_in));
		}
		if (def->code() == CPUI_INT_SUB) {
			const Varnode *i0 = def->getIn(0);
			const Varnode *i1 = def->getIn(1);
			if (!i1->isConstant()) {
				return false;
			}
			uintb c = i1->getOffset() & mask;
			if (c != 1 && c != mask) {
				return false;
			}
			return vnSame(stripLowPreservingCast(base), stripLowPreservingCast(i0));
		}
		return false;
	};
	return matchesPlusMinus1(a, b) || matchesPlusMinus1(b, a);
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
	/* Note: min_sum == max_sum on every bit where known_carry is 1. */
	KnownBits out;
	out.ones = known_out & min_sum;
	out.zeros = known_out & (~min_sum);
	return out;
}

/**
 * \brief Sound bottom-up memoized known-bits analysis (must-zero and must-one masks)
 *        over pure integer/bitwise SSA ops.
 *
 * Unlike Varnode::getNZMask(), this does not trust global fixed-point masks over
 * MULTIEQUAL/loop/switch variables before jump-table recovery has converged.
 */
static KnownBits evalKnownBitsLocal(const Varnode *vn, int depth, OpaqueEvalCtx &ctx) {
	if (!vn || vn->getSize() <= 0 || vn->getSize() > 8) {
		return { 0, 0 };
	}
	uintb full = calc_mask(vn->getSize());
	if (vn->isConstant()) {
		uintb v = vn->getOffset() & full;
		return { (~v) & full, v };
	}
	if (depth > kMaxEvalDepth || !vn->isWritten()) {
		return { 0, 0 };
	}
	auto it = ctx.kb_memo.find(vn);
	if (it != ctx.kb_memo.end()) {
		return it->second;
	}
	/* Insert TOP sentinel first to guard against any unexpected cyclic def chain */
	ctx.kb_memo.emplace(vn, KnownBits{ 0, 0 });
	const PcodeOp *def = vn->getDef();
	KnownBits res{ 0, 0 };
	if (!def) {
		return res;
	}
	const int bits = vn->getSize() * 8;
	switch (def->code()) {
	case CPUI_COPY:
	case CPUI_CAST: {
		KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx);
		res = { a.zeros & full, a.ones & full };
		break;
	}
	case CPUI_INT_ZEXT: {
		const Varnode *in0 = def->getIn(0);
		if (in0 && in0->getSize() > 0 && in0->getSize() <= 8) {
			uintb in_mask = calc_mask(in0->getSize());
			KnownBits a = evalKnownBitsLocal(in0, depth + 1, ctx);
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
			KnownBits a = evalKnownBitsLocal(in0, depth + 1, ctx);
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
					KnownBits a = evalKnownBitsLocal(in0, depth + 1, ctx);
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
			KnownBits hi = evalKnownBitsLocal(hi_vn, depth + 1, ctx);
			KnownBits lo = evalKnownBitsLocal(lo_vn, depth + 1, ctx);
			res.zeros = ((hi.zeros << lo_bits) | (lo.zeros & lo_mask)) & full;
			res.ones = ((hi.ones << lo_bits) | (lo.ones & lo_mask)) & full;
		}
		break;
	}
	case CPUI_INT_NEGATE: {
		KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx);
		res = { a.ones & full, a.zeros & full };
		break;
	}
	case CPUI_INT_2COMP: {
		KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx);
		KnownBits inv{ a.ones & full, a.zeros & full };
		KnownBits zero{ full, 0 };
		res = kbAddCarry(inv, zero, 1, full);
		break;
	}
	case CPUI_INT_AND: {
		KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx);
		KnownBits b = evalKnownBitsLocal(def->getIn(1), depth + 1, ctx);
		res.zeros = (a.zeros | b.zeros) & full;
		res.ones = (a.ones & b.ones) & full;
		break;
	}
	case CPUI_INT_OR: {
		KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx);
		KnownBits b = evalKnownBitsLocal(def->getIn(1), depth + 1, ctx);
		res.zeros = (a.zeros & b.zeros) & full;
		res.ones = (a.ones | b.ones) & full;
		break;
	}
	case CPUI_INT_XOR: {
		KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx);
		KnownBits b = evalKnownBitsLocal(def->getIn(1), depth + 1, ctx);
		res.zeros = ((a.zeros & b.zeros) | (a.ones & b.ones)) & full;
		res.ones = ((a.zeros & b.ones) | (a.ones & b.zeros)) & full;
		break;
	}
	case CPUI_INT_ADD: {
		KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx);
		KnownBits b = evalKnownBitsLocal(def->getIn(1), depth + 1, ctx);
		res = kbAddCarry(a, b, 0, full);
		break;
	}
	case CPUI_INT_SUB: {
		KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx);
		KnownBits b = evalKnownBitsLocal(def->getIn(1), depth + 1, ctx);
		KnownBits inv_b{ b.ones & full, b.zeros & full };
		res = kbAddCarry(a, inv_b, 1, full);
		break;
	}
	case CPUI_INT_LEFT:
		if (def->getIn(1)->isConstant()) {
			uintb sh = def->getIn(1)->getOffset();
			if (sh >= static_cast<uintb>(bits)) {
				res = { full, 0 };
			} else if (sh == 0) {
				KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx);
				res = { a.zeros & full, a.ones & full };
			} else {
				KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx);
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
				KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx);
				res = { a.zeros & full, a.ones & full };
			} else {
				KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx);
				uintb hi_zeros = full & ~(full >> sh);
				res.zeros = ((a.zeros >> sh) | hi_zeros) & full;
				res.ones = (a.ones >> sh) & full;
			}
		}
		break;
	case CPUI_INT_SRIGHT:
		if (def->getIn(1)->isConstant()) {
			uintb sh = def->getIn(1)->getOffset();
			KnownBits a = evalKnownBitsLocal(def->getIn(0), depth + 1, ctx);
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
	default:
		break;
	}
	res.zeros &= full;
	res.ones &= full;
	if (res.zeros & res.ones) {
		uintb conflict = res.zeros & res.ones;
		res.zeros &= ~conflict;
		res.ones &= ~conflict;
	}
	ctx.kb_memo[vn] = res;
	return res;
}

/**
 * \brief Sound 4-bit bitmask of possible residues modulo 4 for \p vn (bit r set iff vn % 4 may be r).
 *
 * Bit 0..3 represent residues 0, 1, 2, 3. 0x0f is TOP (all residues possible).
 * Sound for any byte-width >= 1 because modular arithmetic mod 2^(8*k) preserves mod 4.
 */
static uint8_t evalMod4Mask(const Varnode *vn, int depth, OpaqueEvalCtx &ctx) {
	if (!vn || depth > kMaxEvalDepth || vn->getSize() < 1) {
		return 0x0f;
	}
	if (vn->isConstant()) {
		return static_cast<uint8_t>(1u << (vn->getOffset() & 3u));
	}
	auto memo_it = ctx.mod4_memo.find(vn);
	if (memo_it != ctx.mod4_memo.end()) {
		return memo_it->second;
	}
	ctx.mod4_memo.emplace(vn, 0x0f);
	uint8_t kb_mask = 0;
	KnownBits kb = evalKnownBitsLocal(vn, depth + 1, ctx);
	uintb must_zero = kb.zeros & 3u;
	uintb must_one = kb.ones & 3u;
	for (uint8_t r = 0; r < 4; r++) {
		if ((r & must_zero) == 0 && (r & must_one) == must_one) {
			kb_mask |= static_cast<uint8_t>(1u << r);
		}
	}
	if (!vn->isWritten()) {
		ctx.mod4_memo[vn] = kb_mask;
		return kb_mask;
	}
	const PcodeOp *def = vn->getDef();
	OpCode opc = def->code();
	uint8_t res = 0x0f;

	switch (opc) {
	case CPUI_COPY:
	case CPUI_INT_ZEXT:
	case CPUI_INT_SEXT:
		res = evalMod4Mask(def->getIn(0), depth + 1, ctx);
		break;
	case CPUI_SUBPIECE:
		if (def->getIn(1)->isConstant() && def->getIn(1)->getOffset() == 0) {
			res = evalMod4Mask(def->getIn(0), depth + 1, ctx);
		}
		break;
	case CPUI_INT_2COMP: {
		uint8_t m = evalMod4Mask(def->getIn(0), depth + 1, ctx);
		res = 0;
		for (uint8_t r = 0; r < 4; r++) {
			if (m & (1u << r)) {
				res |= static_cast<uint8_t>(1u << ((4u - r) & 3u));
			}
		}
		break;
	}
	case CPUI_INT_NEGATE: {
		uint8_t m = evalMod4Mask(def->getIn(0), depth + 1, ctx);
		res = 0;
		for (uint8_t r = 0; r < 4; r++) {
			if (m & (1u << r)) {
				res |= static_cast<uint8_t>(1u << ((~r) & 3u));
			}
		}
		break;
	}
	case CPUI_INT_ADD:
	case CPUI_INT_SUB:
	case CPUI_INT_AND:
	case CPUI_INT_OR:
	case CPUI_INT_XOR: {
		uint8_t m0 = evalMod4Mask(def->getIn(0), depth + 1, ctx);
		uint8_t m1 = evalMod4Mask(def->getIn(1), depth + 1, ctx);
		res = 0;
		for (uint8_t a = 0; a < 4; a++) {
			if (!(m0 & (1u << a))) {
				continue;
			}
			for (uint8_t b = 0; b < 4; b++) {
				if (!(m1 & (1u << b))) {
					continue;
				}
				uint8_t v = 0;
				if (opc == CPUI_INT_ADD) {
					v = (a + b) & 3u;
				} else if (opc == CPUI_INT_SUB) {
					v = (a - b) & 3u;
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
		break;
	}
	case CPUI_INT_MULT: {
		const Varnode *i0 = def->getIn(0);
		const Varnode *i1 = def->getIn(1);
		if (vnSame(stripLowPreservingCast(i0), stripLowPreservingCast(i1))) {
			/* x * x mod 4 is always in {0, 1} */
			res = 0x03;
			break;
		}
		if (isConsecutivePair(i0, i1)) {
			/* x * (x +/- 1) is always even: mod 4 in {0, 2} */
			res = 0x05;
			break;
		}
		uint8_t m0 = evalMod4Mask(i0, depth + 1, ctx);
		uint8_t m1 = evalMod4Mask(i1, depth + 1, ctx);
		res = 0;
		for (uint8_t a = 0; a < 4; a++) {
			if (!(m0 & (1u << a))) {
				continue;
			}
			for (uint8_t b = 0; b < 4; b++) {
				if (m1 & (1u << b)) {
					res |= static_cast<uint8_t>(1u << ((a * b) & 3u));
				}
			}
		}
		break;
	}
	case CPUI_INT_LEFT: {
		if (def->getIn(1)->isConstant()) {
			uintb sh = def->getIn(1)->getOffset();
			if (sh >= 2) {
				res = 0x01; /* multiple of 4 */
			} else if (sh == 1) {
				uint8_t m = evalMod4Mask(def->getIn(0), depth + 1, ctx);
				res = 0;
				for (uint8_t a = 0; a < 4; a++) {
					if (m & (1u << a)) {
						res |= static_cast<uint8_t>(1u << ((a << 1u) & 3u));
					}
				}
			} else {
				res = evalMod4Mask(def->getIn(0), depth + 1, ctx);
			}
		}
		break;
	}
	case CPUI_INT_REM:
	case CPUI_INT_SREM:
		if (def->getIn(1)->isConstant() && def->getIn(1)->getOffset() == 2) {
			uint8_t m = evalMod4Mask(def->getIn(0), depth + 1, ctx);
			/* If input is proven even (bits 0 and 2 only), remainder mod 2 is 0 */
			if ((m & 0x0a) == 0) {
				res = 0x01;
			} else if ((m & 0x05) == 0 && opc == CPUI_INT_REM) {
				res = 0x02;
			}
		}
		break;
	default:
		break;
	}

	uint8_t combined = static_cast<uint8_t>(res & kb_mask);
	ctx.mod4_memo[vn] = combined;
	return combined;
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

	switch (opc) {
	case CPUI_COPY:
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
		bool v0 = false, v1 = false;
		bool k0 = evalConstBool(def->getIn(0), v0, depth + 1, ctx);
		bool k1 = evalConstBool(def->getIn(1), v1, depth + 1, ctx);
		if (opc == CPUI_BOOL_AND) {
			if ((k0 && !v0) || (k1 && !v1)) {
				out_val = false;
				return true;
			}
			if (k0 && k1) {
				out_val = v0 && v1;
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
		} else {
			if (k0 && k1) {
				out_val = (v0 != v1);
				return true;
			}
			if (vnSame(def->getIn(0), def->getIn(1))) {
				out_val = false;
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
			KnownBits ka = evalKnownBitsLocal(a, depth + 1, ctx);
			KnownBits kb = evalKnownBitsLocal(b, depth + 1, ctx);
			/* Bit-level disjointness: a bit proven 1 in one and 0 in the other */
			if (((ka.ones & kb.zeros) != 0) || ((ka.zeros & kb.ones) != 0)) {
				out_val = !is_eq;
				return true;
			}
			/* Both sides completely concrete */
			if (((ka.zeros | ka.ones) & full) == full && ((kb.zeros | kb.ones) & full) == full) {
				out_val = is_eq ? (ka.ones == kb.ones) : (ka.ones != kb.ones);
				return true;
			}
			/* Mod-4 residue lattice disjointness */
			uint8_t ma = evalMod4Mask(a, depth + 1, ctx);
			uint8_t mb = evalMod4Mask(b, depth + 1, ctx);
			if (ma && mb && (ma & mb) == 0) {
				out_val = !is_eq;
				return true;
			}
			/* Both collapse to exact same singleton mod-4 residue and upper bits are all known zero */
			uintb nzm_a = (~ka.zeros) & full;
			uintb nzm_b = (~kb.zeros) & full;
			if (ma && ma == mb && (ma & (ma - 1)) == 0 &&
				(nzm_a & ~static_cast<uintb>(3u)) == 0 &&
				(nzm_b & ~static_cast<uintb>(3u)) == 0) {
				out_val = is_eq;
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
		KnownBits ka = evalKnownBitsLocal(a, depth + 1, ctx);
		KnownBits kb = evalKnownBitsLocal(b, depth + 1, ctx);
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
		int bits = a->getSize() * 8;
		uintb full = calc_mask(a->getSize());
		uintb sign = static_cast<uintb>(1ULL) << (bits - 1);
		auto signedBounds = [&](const KnownBits &k, int64_t &lo, int64_t &hi) {
			uintb umin = k.ones & full;
			uintb umax = (~k.zeros) & full;
			if (k.zeros & sign) {
				lo = signExtendWidth(umin, bits);
				hi = signExtendWidth(umax, bits);
			} else if (k.ones & sign) {
				lo = signExtendWidth(umin, bits);
				hi = signExtendWidth(umax, bits);
			} else {
				lo = signExtendWidth(umin | sign, bits);
				hi = signExtendWidth(umax & ~sign, bits);
			}
		};
		int64_t a_lo = 0, a_hi = 0, b_lo = 0, b_hi = 0;
		signedBounds(evalKnownBitsLocal(a, depth + 1, ctx), a_lo, a_hi);
		signedBounds(evalKnownBitsLocal(b, depth + 1, ctx), b_lo, b_hi);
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
	default:
		return false;
	}
}

} // namespace

int4 ActionDeobfOpaque::apply(Funcdata &data) {
	if (total_rewrites >= max_rewrites || data.isJumptableRecoveryOn()) {
		return 0;
	}
	const BlockGraph &graph(data.getBasicBlocks());
	OpaqueEvalCtx ctx;
	for (int4 i = 0; i < graph.getSize() && total_rewrites < max_rewrites; ++i) {
		auto *bb = static_cast<BlockBasic *>(graph.getBlock(i));
		if (!bb || bb->sizeOut() != 2) {
			continue;
		}
		/* Never prune a bounds guard directly protecting a switch/indirect jump. */
		auto *out0 = static_cast<BlockBasic *>(bb->getOut(0));
		auto *out1 = static_cast<BlockBasic *>(bb->getOut(1));
		if ((out0 && out0->lastOp() && out0->lastOp()->code() == CPUI_BRANCHIND) ||
			(out1 && out1->lastOp() && out1->lastOp()->code() == CPUI_BRANCHIND)) {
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
		if (!evalConstBool(cond, proven, 0, ctx)) {
			continue;
		}
		int4 dead_slot = (proven != cbranch->isBooleanFlip()) ? 0 : 1;
		data.removeBranch(bb, dead_slot);
		ctx.kb_memo.clear();
		ctx.mod4_memo.clear();
		count += 1;
		total_rewrites += 1;
	}
	return 0;
}

} // namespace rz_ghidra_deobf
