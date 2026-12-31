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

using namespace ghidra;

namespace rz_ghidra_deobf {

namespace {

constexpr int kMaxEvalDepth = 12;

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
		if (!other || !other->isWritten()) {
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

/**
 * \brief Sound bottom-up local non-zero bitmask over pure integer/bitwise ops.
 *
 * Unlike Varnode::getNZMask(), this does not trust global fixed-point masks over
 * MULTIEQUAL/loop/switch variables before jump-table recovery has converged.
 */
static uintb evalNZMaskLocal(const Varnode *vn, int depth) {
	if (!vn || vn->getSize() <= 0 || vn->getSize() > 8) {
		return ~static_cast<uintb>(0);
	}
	uintb full = calc_mask(vn->getSize());
	if (depth > kMaxEvalDepth) {
		return full;
	}
	if (vn->isConstant()) {
		return vn->getOffset() & full;
	}
	if (!vn->isWritten()) {
		return full;
	}
	const PcodeOp *def = vn->getDef();
	if (!def) {
		return full;
	}
	switch (def->code()) {
	case CPUI_COPY:
	case CPUI_CAST:
		return evalNZMaskLocal(def->getIn(0), depth + 1) & full;
	case CPUI_INT_ZEXT:
		return evalNZMaskLocal(def->getIn(0), depth + 1) & full;
	case CPUI_SUBPIECE:
		if (def->getIn(1)->isConstant()) {
			uintb sh = def->getIn(1)->getOffset();
			if (sh >= 8) {
				return 0;
			}
			return (evalNZMaskLocal(def->getIn(0), depth + 1) >> (sh * 8)) & full;
		}
		return full;
	case CPUI_INT_AND:
		return evalNZMaskLocal(def->getIn(0), depth + 1) & evalNZMaskLocal(def->getIn(1), depth + 1) & full;
	case CPUI_INT_OR:
	case CPUI_INT_XOR:
		return (evalNZMaskLocal(def->getIn(0), depth + 1) | evalNZMaskLocal(def->getIn(1), depth + 1)) & full;
	case CPUI_INT_LEFT:
		if (def->getIn(1)->isConstant()) {
			uintb sh = def->getIn(1)->getOffset();
			if (sh >= static_cast<uintb>(vn->getSize() * 8)) {
				return 0;
			}
			return (evalNZMaskLocal(def->getIn(0), depth + 1) << sh) & full;
		}
		return full;
	case CPUI_INT_RIGHT:
		if (def->getIn(1)->isConstant()) {
			uintb sh = def->getIn(1)->getOffset();
			if (sh >= static_cast<uintb>(vn->getSize() * 8)) {
				return 0;
			}
			return (evalNZMaskLocal(def->getIn(0), depth + 1) >> sh) & full;
		}
		return full;
	default:
		return full;
	}
}

/**
 * \brief Sound 4-bit bitmask of possible residues modulo 4 for \p vn (bit r set iff vn % 4 may be r).
 *
 * Bit 0..3 represent residues 0, 1, 2, 3. 0x0f is TOP (all residues possible).
 * Sound for any byte-width >= 1 because modular arithmetic mod 2^(8*k) preserves mod 4.
 */
static uint8_t evalMod4Mask(const Varnode *vn, int depth) {
	if (!vn || depth > kMaxEvalDepth || vn->getSize() < 1) {
		return 0x0f;
	}
	if (vn->isConstant()) {
		return static_cast<uint8_t>(1u << (vn->getOffset() & 3u));
	}
	uint8_t nzm_mask = 0;
	uintb nzm = evalNZMaskLocal(vn, depth + 1) & 3u;
	for (uint8_t r = 0; r < 4; r++) {
		if ((r & ~nzm) == 0) {
			nzm_mask |= static_cast<uint8_t>(1u << r);
		}
	}
	if (!vn->isWritten()) {
		return nzm_mask;
	}
	const PcodeOp *def = vn->getDef();
	OpCode opc = def->code();
	uint8_t res = 0x0f;

	switch (opc) {
	case CPUI_COPY:
	case CPUI_INT_ZEXT:
	case CPUI_INT_SEXT:
		res = evalMod4Mask(def->getIn(0), depth + 1);
		break;
	case CPUI_SUBPIECE:
		if (def->getIn(1)->isConstant() && def->getIn(1)->getOffset() == 0) {
			res = evalMod4Mask(def->getIn(0), depth + 1);
		}
		break;
	case CPUI_INT_2COMP: {
		uint8_t m = evalMod4Mask(def->getIn(0), depth + 1);
		res = 0;
		for (uint8_t r = 0; r < 4; r++) {
			if (m & (1u << r)) {
				res |= static_cast<uint8_t>(1u << ((4u - r) & 3u));
			}
		}
		break;
	}
	case CPUI_INT_NEGATE: {
		uint8_t m = evalMod4Mask(def->getIn(0), depth + 1);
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
		uint8_t m0 = evalMod4Mask(def->getIn(0), depth + 1);
		uint8_t m1 = evalMod4Mask(def->getIn(1), depth + 1);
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
		uint8_t m0 = evalMod4Mask(i0, depth + 1);
		uint8_t m1 = evalMod4Mask(i1, depth + 1);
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
				uint8_t m = evalMod4Mask(def->getIn(0), depth + 1);
				res = 0;
				for (uint8_t a = 0; a < 4; a++) {
					if (m & (1u << a)) {
						res |= static_cast<uint8_t>(1u << ((a << 1u) & 3u));
					}
				}
			} else {
				res = evalMod4Mask(def->getIn(0), depth + 1);
			}
		}
		break;
	}
	case CPUI_INT_REM:
	case CPUI_INT_SREM:
		if (def->getIn(1)->isConstant() && def->getIn(1)->getOffset() == 2) {
			uint8_t m = evalMod4Mask(def->getIn(0), depth + 1);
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

	return static_cast<uint8_t>(res & nzm_mask);
}

static bool evalConstBool(const Varnode *vn, bool &out_val, int depth) {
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
		return evalConstBool(def->getIn(0), out_val, depth + 1);
	case CPUI_BOOL_NEGATE: {
		bool inner = false;
		if (evalConstBool(def->getIn(0), inner, depth + 1)) {
			out_val = !inner;
			return true;
		}
		return false;
	}
	case CPUI_BOOL_AND:
	case CPUI_BOOL_OR:
	case CPUI_BOOL_XOR: {
		bool v0 = false, v1 = false;
		bool k0 = evalConstBool(def->getIn(0), v0, depth + 1);
		bool k1 = evalConstBool(def->getIn(1), v1, depth + 1);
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
		/* Constant vs local NZMask disjointness */
		uintb nzm_a = evalNZMaskLocal(a, depth + 1);
		uintb nzm_b = evalNZMaskLocal(b, depth + 1);
		if (a->isConstant() && ((a->getOffset() & ~nzm_b) != 0)) {
			out_val = !is_eq;
			return true;
		}
		if (b->isConstant() && ((b->getOffset() & ~nzm_a) != 0)) {
			out_val = !is_eq;
			return true;
		}
		/* Mod-4 residue lattice disjointness */
		uint8_t ma = evalMod4Mask(a, depth + 1);
		uint8_t mb = evalMod4Mask(b, depth + 1);
		if (ma && mb && (ma & mb) == 0) {
			out_val = !is_eq;
			return true;
		}
		/* Both collapse to exact same singleton mod-4 residue and local NZMask <= 3 */
		if (ma && ma == mb && (ma & (ma - 1)) == 0 &&
			(nzm_a & ~static_cast<uintb>(3u)) == 0 &&
			(nzm_b & ~static_cast<uintb>(3u)) == 0) {
			out_val = is_eq;
			return true;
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
		uintb full = calc_mask(a->getSize());
		if (!inclusive && b->isConstant() && b->getOffset() == 0) {
			out_val = false; /* x <u 0 */
			return true;
		}
		if (inclusive && b->isConstant() && (b->getOffset() & full) == full) {
			out_val = true; /* x <=u MAX */
			return true;
		}
		if (b->isConstant()) {
			uintb max_a = evalNZMaskLocal(a, depth + 1);
			if (inclusive ? (max_a <= b->getOffset()) : (max_a < b->getOffset())) {
				out_val = true;
				return true;
			}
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
		if (!evalConstBool(cond, proven, 0)) {
			continue;
		}
		int4 dead_slot = (proven != cbranch->isBooleanFlip()) ? 0 : 1;
		data.removeBranch(bb, dead_slot);
		count += 1;
		total_rewrites += 1;
	}
	return 0;
}

} // namespace rz_ghidra_deobf
