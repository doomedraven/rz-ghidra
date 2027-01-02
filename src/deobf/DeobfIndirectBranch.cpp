// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

#include "DeobfIndirectBranch.h"
#include "DeobfExprEval.h"

#include <architecture.hh>
#include <block.hh>
#include <jumptable.hh>
#include <op.hh>
#include <varnode.hh>

#include <unordered_set>
#include <vector>

using namespace ghidra;

namespace rz_ghidra_deobf {

namespace {

constexpr int kMaxIndBranchDepth = 16;
constexpr int kMaxIndBranchNodes = 64;

struct TwoValSelector {
	Varnode *vn = nullptr;
	bool is_bool = false;
	uintb v0 = 0;
	uintb v1 = 0;
};

bool isBoolProducer(const Varnode *vn)
{
	if (!vn || vn->getSize() != 1 || vn->isFree())
		return false;
	if (!vn->isWritten()) {
		const Datatype *dt = vn->getType();
		return dt && dt->getMetatype() == TYPE_BOOL;
	}
	const PcodeOp *def = vn->getDef();
	if (!def)
		return false;
	switch (def->code()) {
	case CPUI_INT_EQUAL:
	case CPUI_INT_NOTEQUAL:
	case CPUI_INT_LESS:
	case CPUI_INT_LESSEQUAL:
	case CPUI_INT_SLESS:
	case CPUI_INT_SLESSEQUAL:
	case CPUI_BOOL_NEGATE:
	case CPUI_BOOL_AND:
	case CPUI_BOOL_OR:
	case CPUI_BOOL_XOR:
	case CPUI_FLOAT_EQUAL:
	case CPUI_FLOAT_NOTEQUAL:
	case CPUI_FLOAT_LESS:
	case CPUI_FLOAT_LESSEQUAL:
		return true;
	default:
		return false;
	}
}

bool extractTwoConstPhi(Varnode *vn, const Funcdata &data, uintb &c0, uintb &c1)
{
	if (!vn || vn->isFree() || !vn->isWritten())
		return false;
	const int4 sz = vn->getSize();
	if (sz <= 0 || sz > 8)
		return false;
	const PcodeOp *def = vn->getDef();
	if (!def || def->code() != CPUI_MULTIEQUAL || def->numInput() < 2)
		return false;
	StateEnv empty;
	bool have0 = false;
	bool have1 = false;
	for (int4 i = 0; i < def->numInput(); ++i) {
		uintb val = 0;
		if (!evalExprWithState(def->getIn(i), empty, val, &data))
			return false;
		if (!have0) {
			c0 = val;
			have0 = true;
		} else if (val == c0) {
			continue;
		} else if (!have1) {
			c1 = val;
			have1 = true;
		} else if (val != c1) {
			return false;
		}
	}
	return have0 && have1 && c0 != c1;
}

bool findSingleSelectorRec(
	Varnode *vn,
	const Funcdata &data,
	int depth,
	int &nodes,
	std::unordered_set<const Varnode *> &visited,
	TwoValSelector &sel)
{
	if (!vn || depth > kMaxIndBranchDepth || ++nodes > kMaxIndBranchNodes)
		return false;
	if (vn->isConstant())
		return true;
	if (vn->getSize() <= 0 || vn->getSize() > 8)
		return false;
	if (sel.vn == vn)
		return true;
	if (!visited.insert(vn).second)
		return true;

	auto recordLeaf = [&](Varnode *leaf, bool is_bool, uintb v0, uintb v1) -> bool {
		if (leaf->isFree())
			return false;
		if (!sel.vn) {
			sel.vn = leaf;
			sel.is_bool = is_bool;
			sel.v0 = v0;
			sel.v1 = v1;
			return true;
		}
		return sel.vn == leaf;
	};

	if (isBoolProducer(vn)) {
		return recordLeaf(vn, true, 0, 1);
	}
	if (!vn->isWritten())
		return false;
	PcodeOp *def = vn->getDef();
	if (!def)
		return false;

	const OpCode opc = def->code();
	if (opc == CPUI_MULTIEQUAL) {
		uintb inv_c = 0;
		if (evalConstLoopPhi(vn, data, depth + 1, inv_c))
			return true;
		uintb c0 = 0, c1 = 0;
		if (!extractTwoConstPhi(vn, data, c0, c1))
			return false;
		return recordLeaf(vn, false, c0, c1);
	}

	switch (opc) {
	case CPUI_COPY:
	case CPUI_CAST:
	case CPUI_INT_ZEXT:
	case CPUI_INT_SEXT:
	case CPUI_INT_NEGATE:
	case CPUI_INT_2COMP:
		return findSingleSelectorRec(def->getIn(0), data, depth + 1, nodes, visited, sel);
	case CPUI_SUBPIECE:
		if (!def->getIn(1)->isConstant())
			return false;
		return findSingleSelectorRec(def->getIn(0), data, depth + 1, nodes, visited, sel);
	case CPUI_LOAD: {
		if (def->numInput() < 2 || !def->getIn(0)->isConstant())
			return false;
		AddrSpace *spc = def->getIn(0)->getSpaceFromConst();
		Architecture *arch = data.getArch();
		if (!spc || !arch || spc->getType() != IPTR_PROCESSOR || spc == arch->getStackSpace() ||
			(spc != arch->getDefaultDataSpace() && spc != arch->getDefaultCodeSpace()))
			return false;
		return findSingleSelectorRec(def->getIn(1), data, depth + 1, nodes, visited, sel);
	}
	case CPUI_PTRSUB:
	case CPUI_PIECE:
		return findSingleSelectorRec(def->getIn(0), data, depth + 1, nodes, visited, sel) &&
			findSingleSelectorRec(def->getIn(1), data, depth + 1, nodes, visited, sel);
	case CPUI_PTRADD:
		if (def->numInput() < 3 || !def->getIn(2)->isConstant())
			return false;
		return findSingleSelectorRec(def->getIn(0), data, depth + 1, nodes, visited, sel) &&
			findSingleSelectorRec(def->getIn(1), data, depth + 1, nodes, visited, sel);
	case CPUI_INT_AND: {
		const TwoValSelector saved_sel = sel;
		const int saved_nodes = nodes;
		auto saved_visited = visited;
		if (findSingleSelectorRec(def->getIn(0), data, depth + 1, nodes, visited, sel) &&
			findSingleSelectorRec(def->getIn(1), data, depth + 1, nodes, visited, sel)) {
			return true;
		}
		// Fallback: arbitrary (x & 1) produces strictly {0, 1}.
		const Varnode *i0 = def->getIn(0);
		const Varnode *i1 = def->getIn(1);
		if ((i1->isConstant() && (i1->getOffset() & maskForSize(i1->getSize())) == 1) ||
			(i0->isConstant() && (i0->getOffset() & maskForSize(i0->getSize())) == 1)) {
			sel = saved_sel;
			nodes = saved_nodes;
			visited = std::move(saved_visited);
			return recordLeaf(vn, vn->getSize() == 1, 0, 1);
		}
		return false;
	}
	case CPUI_INT_ADD:
	case CPUI_INT_SUB:
	case CPUI_INT_MULT:
	case CPUI_INT_LEFT:
	case CPUI_INT_RIGHT:
	case CPUI_INT_SRIGHT:
	case CPUI_INT_OR:
	case CPUI_INT_XOR:
		return findSingleSelectorRec(def->getIn(0), data, depth + 1, nodes, visited, sel) &&
			findSingleSelectorRec(def->getIn(1), data, depth + 1, nodes, visited, sel);
	default:
		return false;
	}
}

} // namespace

int4 ActionDeobfIndirectBranch::apply(Funcdata &data)
{
	if (total_rewrites >= max_rewrites || data.isJumptableRecoveryOn() || data.hasRestartPending())
		return 0;

	// Note: Funcdata::beginOp(CPUI_BRANCHIND) is unsupported by PcodeOpBank and
	// always returns an empty range; collect BRANCHIND ops via JumpTable list.
	std::vector<PcodeOp *> branchinds;
	branchinds.reserve(static_cast<size_t>(data.numJumpTables()));
	for (int4 i = 0; i < data.numJumpTables(); ++i) {
		JumpTable *jt = data.getJumpTable(i);
		if (!jt || jt->isOverride())
			continue;
		PcodeOp *op = jt->getIndirectOp();
		if (op && !op->isDead() && op->code() == CPUI_BRANCHIND)
			branchinds.push_back(op);
	}

	for (PcodeOp *op : branchinds) {
		if (total_rewrites >= max_rewrites || data.hasRestartPending())
			break;
		if (!op || op->isDead() || op->code() != CPUI_BRANCHIND ||
			op->numInput() != 1 || op->isBooleanFlip() || op->isFallthruTrue())
			continue;

		BlockBasic *bb = op->getParent();
		if (!bb || bb->sizeOut() != 2 || bb->lastOp() != op)
			continue;
		auto *out0 = static_cast<BlockBasic *>(bb->getOut(0));
		auto *out1 = static_cast<BlockBasic *>(bb->getOut(1));
		if (!out0 || !out1 || out0 == out1 ||
			out0->getStart().isInvalid() || out1->getStart().isInvalid())
			continue;

		JumpTable *jt = data.findJumpTable(op);
		// Never delete manual JumpTable overrides: ActionRestartGroup and Pass 2
		// clearAnalysis() rely on override JumpTables remaining in jumpvec.
		if (!jt || jt->isOverride() || jt->isPartial())
			continue;

		Varnode *sw_vn = op->getIn(0);
		if (!sw_vn)
			continue;

		TwoValSelector sel;
		int nodes = 0;
		std::unordered_set<const Varnode *> visited;
		if (!findSingleSelectorRec(sw_vn, data, 0, nodes, visited, sel) || !sel.vn)
			continue;

		StateEnv env0;
		env0.count = 1;
		env0.vns[0] = sel.vn;
		env0.vals[0] = sel.v0;
		StateEnv env1 = env0;
		env1.vals[0] = sel.v1;

		uintb res0 = 0, res1 = 0;
		if (!evalExprWithState(sw_vn, env0, res0, &data) ||
			!evalExprWithState(sw_vn, env1, res1, &data) ||
			res0 == res1)
			continue;

		const BlockBasic *dst0 = nullptr;
		const BlockBasic *dst1 = nullptr;
		if (jt->isLabelled()) {
			dst0 = lookupJumpTableTarget(jt, bb, res0);
			dst1 = lookupJumpTableTarget(jt, bb, res1);
			if (!dst0 || !dst1 || dst0 == dst1 ||
				!((dst0 == out0 && dst1 == out1) || (dst0 == out1 && dst1 == out0)))
				continue;
		} else {
			// Fallback for unlabelled direct target-address expressions only.
			AddrSpace *spc = out0->getStart().getSpace();
			if (!spc || spc != out1->getStart().getSpace())
				continue;
			const uint4 ws = spc->getWordSize();
			if (ws == 0)
				continue;
			const uintb max_word = spc->getHighest() / ws;
			if (res0 > max_word || res1 > max_word)
				continue;
			const uintb b0 = AddrSpace::addressToByte(res0, ws);
			const uintb b1 = AddrSpace::addressToByte(res1, ws);
			const uintb a0 = out0->getStart().getOffset();
			const uintb a1 = out1->getStart().getOffset();
			if (b0 == a0 && b1 == a1) {
				dst0 = out0;
				dst1 = out1;
			} else if (b0 == a1 && b1 == a0) {
				dst0 = out1;
				dst1 = out0;
			} else {
				continue;
			}
		}

		// Build 1-byte boolean condition that is non-zero iff we branch to out1 (TRUE slot).
		const uintb val_for_out1 = (dst1 == out1) ? sel.v1 : sel.v0;
		Varnode *cond_vn = nullptr;
		if (sel.is_bool && sel.vn->getSize() == 1 && (sel.v0 == 0 && sel.v1 == 1)) {
			if (val_for_out1 == 1) {
				cond_vn = sel.vn;
			} else {
				PcodeOp *neg = data.newOp(1, op->getAddr());
				data.opSetOpcode(neg, CPUI_BOOL_NEGATE);
				cond_vn = data.newUniqueOut(1, neg);
				data.opSetInput(neg, sel.vn, 0);
				data.opInsertBefore(neg, op);
			}
		} else {
			PcodeOp *cmp = data.newOp(2, op->getAddr());
			data.opSetOpcode(cmp, CPUI_INT_EQUAL);
			cond_vn = data.newUniqueOut(1, cmp);
			data.opSetInput(cmp, sel.vn, 0);
			data.opSetInput(cmp, data.newConstant(sel.vn->getSize(), val_for_out1), 1);
			data.opInsertBefore(cmp, op);
		}

		const bool had_default_edge = bb->isDefaultBranch(0) || bb->isDefaultBranch(1);
		data.opSetOpcode(op, CPUI_CBRANCH);
		data.opSetInput(op, data.newCodeRef(out1->getStart()), 0);
		data.opInsertInput(op, cond_vn, 1);
		data.removeJumpTable(jt);
		if (had_default_edge) {
			// Trigger Funcdata::structureReset() without mutating any edges to clear
			// stale FlowBlock::f_defaultswitch_edge flags on bb and reset sblocks.
			data.switchEdge(bb, nullptr, nullptr);
		} else {
			data.getStructure().clear();
		}
		count += 1;
		total_rewrites += 1;
	}

	return 0;
}

} // namespace rz_ghidra_deobf
