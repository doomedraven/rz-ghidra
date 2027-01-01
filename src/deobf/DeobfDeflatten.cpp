// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

#include "DeobfDeflatten.h"

#include <architecture.hh>
#include <block.hh>
#include <database.hh>
#include <jumptable.hh>
#include <loadimage.hh>
#include <op.hh>
#include <varnode.hh>

#include <cstdint>
#include <unordered_map>
#include <unordered_set>

using namespace ghidra;

namespace rz_ghidra_deobf {

namespace {

constexpr int kMaxExprDepth = 12;
constexpr int kMaxDispatchSteps = 64;
constexpr int kMaxCollectorDepth = 3;
constexpr int kMaxStateVars = 2;
constexpr int4 kMaxDispatcherInEdges = 512;

struct StateEnv {
	const Varnode *vns[kMaxStateVars] = { nullptr, nullptr };
	uintb vals[kMaxStateVars] = { 0, 0 };
	int count = 0;
};

uintb maskForSize(int4 size)
{
	if (size <= 0 || size >= 8)
		return ~static_cast<uintb>(0);
	return calc_mask(size);
}

intb signExtend(uintb val, int4 size)
{
	if (size <= 0 || size >= 8)
		return static_cast<intb>(val);
	uintb signbit = static_cast<uintb>(1) << (size * 8 - 1);
	val &= maskForSize(size);
	if (val & signbit)
		val |= ~maskForSize(size);
	return static_cast<intb>(val);
}

bool evalExprWithState(
	const Varnode *vn,
	const StateEnv &env,
	int depth,
	uintb &out,
	const Funcdata *ro_data = nullptr);

/**
 * \brief Prove that a CPUI_MULTIEQUAL (possibly across nested loop-header phis)
 *        is strictly loop-invariant with a single constant value \p out.
 *
 * Performs a bounded BFS through MULTIEQUAL/COPY/CAST inputs; all non-cyclic
 * inputs must evaluate to the exact same constant \p out.
 */
bool evalConstLoopPhi(const Varnode *root, const Funcdata &ro_data, int depth, uintb &out)
{
	if (!root || depth > kMaxExprDepth || !root->isWritten() || root->getSize() <= 0 || root->getSize() > 8)
		return false;
	const PcodeOp *rdef = root->getDef();
	if (!rdef || rdef->code() != CPUI_MULTIEQUAL)
		return false;

	std::unordered_set<const Varnode *> phis;
	std::vector<const Varnode *> work;
	work.push_back(root);
	phis.insert(root);

	bool have_const = false;
	uintb const_val = 0;
	StateEnv empty;

	for (size_t wi = 0; wi < work.size(); ++wi) {
		if (work.size() > 16)
			return false;
		const Varnode *cur = work[wi];
		const PcodeOp *def = cur->getDef();
		for (int4 i = 0; i < def->numInput(); ++i) {
			const Varnode *in = def->getIn(i);
			// Unwrap COPY/CAST chain to check for back-edge or nested MULTIEQUAL.
			for (int hop = 0; hop < 4 && in && in->isWritten(); ++hop) {
				const OpCode opc = in->getDef()->code();
				if (opc == CPUI_COPY || opc == CPUI_CAST) {
					in = in->getDef()->getIn(0);
					continue;
				}
				break;
			}
			if (!in)
				return false;
			if (phis.count(in))
				continue;
			if (in->isWritten() && in->getDef() && in->getDef()->code() == CPUI_MULTIEQUAL) {
				if (in->getSize() != root->getSize())
					return false;
				phis.insert(in);
				work.push_back(in);
				continue;
			}
			uintb val = 0;
			if (!evalExprWithState(in, empty, depth + 1, val, &ro_data))
				return false;
			val &= maskForSize(root->getSize());
			if (!have_const) {
				const_val = val;
				have_const = true;
			} else if (val != const_val) {
				return false;
			}
		}
	}
	if (!have_const)
		return false;
	out = const_val;
	return true;
}

bool evalExprWithState(
	const Varnode *vn,
	const StateEnv &env,
	int depth,
	uintb &out,
	const Funcdata *ro_data)
{
	if (!vn || depth > kMaxExprDepth)
		return false;
	const int4 out_sz = vn->getSize();
	if (out_sz <= 0 || out_sz > 8)
		return false;
	const uintb out_mask = maskForSize(out_sz);
	if (vn->isConstant()) {
		out = vn->getOffset() & out_mask;
		return true;
	}
	for (int k = 0; k < env.count; ++k) {
		if (env.vns[k] && vn == env.vns[k]) {
			out = env.vals[k] & out_mask;
			return true;
		}
	}
	if (!vn->isWritten())
		return false;
	const PcodeOp *def = vn->getDef();
	if (!def)
		return false;

	switch (def->code()) {
	case CPUI_COPY:
	case CPUI_CAST: {
		uintb a = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a, ro_data))
			return false;
		out = a & out_mask;
		return true;
	}
	case CPUI_INT_ZEXT: {
		uintb a = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a, ro_data))
			return false;
		out = a & out_mask;
		return true;
	}
	case CPUI_INT_SEXT: {
		const int4 in_sz = def->getIn(0)->getSize();
		if (in_sz <= 0 || in_sz > 8)
			return false;
		uintb a = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a, ro_data))
			return false;
		out = static_cast<uintb>(signExtend(a, in_sz)) & out_mask;
		return true;
	}
	case CPUI_SUBPIECE: {
		if (!def->getIn(1)->isConstant())
			return false;
		const int4 in_sz = def->getIn(0)->getSize();
		if (in_sz <= 0 || in_sz > 8)
			return false;
		uintb a = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a, ro_data))
			return false;
		uintb trunc_bytes = def->getIn(1)->getOffset();
		if (trunc_bytes >= static_cast<uintb>(in_sz)) {
			out = 0;
			return true;
		}
		out = (a >> (trunc_bytes * 8)) & out_mask;
		return true;
	}
	case CPUI_PIECE: {
		const int4 hi_sz = def->getIn(0)->getSize();
		const int4 lo_sz = def->getIn(1)->getSize();
		if (hi_sz <= 0 || lo_sz <= 0 || hi_sz + lo_sz != out_sz || out_sz > 8)
			return false;
		uintb hi = 0, lo = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, hi, ro_data) ||
			!evalExprWithState(def->getIn(1), env, depth + 1, lo, ro_data))
			return false;
		out = ((hi << (lo_sz * 8)) | (lo & maskForSize(lo_sz))) & out_mask;
		return true;
	}
	case CPUI_BOOL_NEGATE: {
		uintb a = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a, ro_data))
			return false;
		out = (a == 0) ? 1 : 0;
		return true;
	}
	case CPUI_INT_NEGATE: {
		uintb a = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a, ro_data))
			return false;
		out = (~a) & out_mask;
		return true;
	}
	case CPUI_INT_2COMP: {
		uintb a = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a, ro_data))
			return false;
		out = (0 - a) & out_mask;
		return true;
	}
	case CPUI_PTRSUB: {
		uintb a = 0, b = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a, ro_data) ||
			!evalExprWithState(def->getIn(1), env, depth + 1, b, ro_data))
			return false;
		out = (a + b) & out_mask;
		return true;
	}
	case CPUI_PTRADD: {
		if (def->numInput() < 3 || !def->getIn(2)->isConstant())
			return false;
		uintb base = 0, idx = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, base, ro_data) ||
			!evalExprWithState(def->getIn(1), env, depth + 1, idx, ro_data))
			return false;
		const int4 idx_sz = def->getIn(1)->getSize();
		if (idx_sz <= 0 || idx_sz > 8)
			return false;
		uintb elem = def->getIn(2)->getOffset();
		uintb scaled = static_cast<uintb>(signExtend(idx, idx_sz)) * elem;
		out = (base + scaled) & out_mask;
		return true;
	}
	case CPUI_MULTIEQUAL:
		if (!ro_data)
			return false;
		return evalConstLoopPhi(vn, *ro_data, depth + 1, out);
	case CPUI_LOAD: {
		if (!ro_data || def->numInput() < 2 || !def->getIn(0)->isConstant())
			return false;
		AddrSpace *spc = def->getIn(0)->getSpaceFromConst();
		Architecture *arch = ro_data->getArch();
		if (!spc || !arch || !arch->loader || !arch->symboltab ||
			spc->getType() != IPTR_PROCESSOR || spc == arch->getStackSpace())
			return false;
		uintb ptr_off = 0;
		if (!evalExprWithState(def->getIn(1), env, depth + 1, ptr_off, ro_data))
			return false;
		uintb byte_off = AddrSpace::addressToByte(ptr_off, spc->getWordSize());
		if (byte_off > (~static_cast<uintb>(0)) - static_cast<uintb>(out_sz - 1))
			return false;
		for (int4 k = 0; k < out_sz; ++k) {
			Address byte_addr(spc, byte_off + static_cast<uintb>(k));
			if ((arch->symboltab->getProperty(byte_addr) & Varnode::readonly) == 0)
				return false;
		}
		uint8_t buf[8] = { 0 };
		try {
			arch->loader->loadFill(buf, out_sz, Address(spc, byte_off));
		} catch (const LowlevelError &) {
			return false;
		}
		uintb val = 0;
		if (spc->isBigEndian()) {
			for (int4 k = 0; k < out_sz; ++k)
				val = (val << 8) | static_cast<uintb>(buf[k]);
		} else {
			for (int4 k = 0; k < out_sz; ++k)
				val |= static_cast<uintb>(buf[k]) << (8 * k);
		}
		out = val & out_mask;
		return true;
	}
	case CPUI_INT_EQUAL:
	case CPUI_INT_NOTEQUAL:
	case CPUI_INT_LESS:
	case CPUI_INT_LESSEQUAL:
	case CPUI_INT_SLESS:
	case CPUI_INT_SLESSEQUAL:
	case CPUI_BOOL_AND:
	case CPUI_BOOL_OR:
	case CPUI_BOOL_XOR:
	case CPUI_INT_ADD:
	case CPUI_INT_SUB:
	case CPUI_INT_AND:
	case CPUI_INT_OR:
	case CPUI_INT_XOR:
	case CPUI_INT_LEFT:
	case CPUI_INT_RIGHT:
	case CPUI_INT_SRIGHT:
	case CPUI_INT_MULT: {
		const int4 in_sz = def->getIn(0)->getSize();
		const int4 in1_sz = def->getIn(1)->getSize();
		if (in_sz <= 0 || in_sz > 8 || in1_sz <= 0 || in1_sz > 8)
			return false;
		uintb a = 0, b = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a, ro_data) ||
			!evalExprWithState(def->getIn(1), env, depth + 1, b, ro_data))
			return false;
		const int4 bits = in_sz * 8;
		switch (def->code()) {
		case CPUI_INT_EQUAL:
			out = (a == b) ? 1 : 0;
			return true;
		case CPUI_INT_NOTEQUAL:
			out = (a != b) ? 1 : 0;
			return true;
		case CPUI_INT_LESS:
			out = (a < b) ? 1 : 0;
			return true;
		case CPUI_INT_LESSEQUAL:
			out = (a <= b) ? 1 : 0;
			return true;
		case CPUI_INT_SLESS:
			out = (signExtend(a, in_sz) < signExtend(b, in_sz)) ? 1 : 0;
			return true;
		case CPUI_INT_SLESSEQUAL:
			out = (signExtend(a, in_sz) <= signExtend(b, in_sz)) ? 1 : 0;
			return true;
		case CPUI_BOOL_AND:
			out = ((a != 0) && (b != 0)) ? 1 : 0;
			return true;
		case CPUI_BOOL_OR:
			out = ((a != 0) || (b != 0)) ? 1 : 0;
			return true;
		case CPUI_BOOL_XOR:
			out = ((a != 0) != (b != 0)) ? 1 : 0;
			return true;
		case CPUI_INT_ADD:
			out = (a + b) & out_mask;
			return true;
		case CPUI_INT_SUB:
			out = (a - b) & out_mask;
			return true;
		case CPUI_INT_AND:
			out = (a & b) & out_mask;
			return true;
		case CPUI_INT_OR:
			out = (a | b) & out_mask;
			return true;
		case CPUI_INT_XOR:
			out = (a ^ b) & out_mask;
			return true;
		case CPUI_INT_LEFT:
			out = (b >= static_cast<uintb>(bits)) ? 0 : ((a << b) & out_mask);
			return true;
		case CPUI_INT_RIGHT:
			out = (b >= static_cast<uintb>(bits)) ? 0 : ((a >> b) & out_mask);
			return true;
		case CPUI_INT_SRIGHT: {
			intb sa = signExtend(a, in_sz);
			if (b >= static_cast<uintb>(bits))
				out = (sa < 0) ? out_mask : 0;
			else
				out = static_cast<uintb>(sa >> b) & out_mask;
			return true;
		}
		case CPUI_INT_MULT:
			out = (a * b) & out_mask;
			return true;
		default:
			return false;
		}
	}
	default:
		return false;
	}
}

bool evalConstOnly(const Varnode *vn, uintb &out)
{
	StateEnv empty;
	return evalExprWithState(vn, empty, 0, out);
}

bool dominates(const FlowBlock *dom, const FlowBlock *node)
{
	const FlowBlock *cur = node;
	for (int guard = 0; cur && guard < 1024; ++guard) {
		if (cur == dom)
			return true;
		cur = cur->getImmedDom();
	}
	return false;
}

bool hasSideEffectOp(const BlockBasic *bb)
{
	for (auto it = bb->beginOp(); it != bb->endOp(); ++it) {
		const PcodeOp *op = *it;
		switch (op->code()) {
		case CPUI_CALL:
		case CPUI_CALLIND:
		case CPUI_CALLOTHER:
		case CPUI_STORE:
		case CPUI_LOAD:
		case CPUI_RETURN:
		case CPUI_NEW:
		case CPUI_INSERT:
			return true;
		default:
			break;
		}
	}
	return false;
}

bool isPureDispatchCandidate(const BlockBasic *bb, const BlockBasic *header)
{
	if (!bb || hasSideEffectOp(bb))
		return false;
	if (bb != header) {
		for (auto it = bb->beginOp(); it != bb->endOp(); ++it) {
			if ((*it)->code() == CPUI_MULTIEQUAL)
				return false;
		}
	}
	return true;
}

bool isOneOf(const PcodeOp *op, const PcodeOp *const *phis, int count)
{
	for (int k = 0; k < count; ++k) {
		if (op == phis[k])
			return true;
	}
	return false;
}

bool usedOnlyBySkippedOrStatePhis(
	const Varnode *vn,
	const PcodeOp *const *state_phis,
	int state_count,
	const std::unordered_set<const BlockBasic *> &skipped_blocks,
	std::unordered_set<const Varnode *> &visited,
	int depth)
{
	if (!vn || depth > 12)
		return false;
	if (!visited.insert(vn).second)
		return true;
	for (auto dit = vn->beginDescend(); dit != vn->endDescend(); ++dit) {
		const PcodeOp *use = *dit;
		if (!use || !use->getParent())
			return false;
		if (isOneOf(use, state_phis, state_count))
			continue;
		if (skipped_blocks.find(use->getParent()) != skipped_blocks.end())
			continue;
		const OpCode opc = use->code();
		if (opc == CPUI_INDIRECT || opc == CPUI_COPY || opc == CPUI_CAST ||
			opc == CPUI_INT_ZEXT || opc == CPUI_INT_SEXT || opc == CPUI_SUBPIECE) {
			if (use->getOut() &&
				usedOnlyBySkippedOrStatePhis(use->getOut(), state_phis, state_count, skipped_blocks, visited, depth + 1))
				continue;
		}
		return false;
	}
	return true;
}

bool allNonPhiOutputsLocalTo(
	const BlockBasic *bb,
	const PcodeOp *const *state_phis,
	int state_count,
	const std::unordered_set<const BlockBasic *> &skipped_blocks)
{
	for (auto it = bb->beginOp(); it != bb->endOp(); ++it) {
		const PcodeOp *op = *it;
		const OpCode opc = op->code();
		if (opc == CPUI_MULTIEQUAL || opc == CPUI_INDIRECT || op->isBranch())
			continue;
		// Ghidra SSA may insert COPY/CAST of a block-local MULTIEQUAL (value pass-through);
		// skipping this block in pre-SSA preserves the underlying live variable across edges.
		if ((opc == CPUI_COPY || opc == CPUI_CAST) && op->getIn(0) && op->getIn(0)->isWritten()) {
			const PcodeOp *in_def = op->getIn(0)->getDef();
			if (in_def && in_def->code() == CPUI_MULTIEQUAL && in_def->getParent() == bb)
				continue;
		}
		const Varnode *out = op->getOut();
		if (!out)
			continue;
		std::unordered_set<const Varnode *> visited;
		if (!usedOnlyBySkippedOrStatePhis(out, state_phis, state_count, skipped_blocks, visited, 0))
			return false;
	}
	return true;
}

/**
 * Unwrap COPY/CAST defined inside \p bb to locate a CPUI_MULTIEQUAL inside \p bb, if any.
 */
const PcodeOp *findLocalPhiForVarnode(const Varnode *vn, const BlockBasic *bb)
{
	const Varnode *cur = vn;
	for (int d = 0; d < 4 && cur && cur->isWritten(); ++d) {
		const PcodeOp *def = cur->getDef();
		if (!def || def->getParent() != bb)
			return nullptr;
		if (def->code() == CPUI_MULTIEQUAL)
			return def;
		if (def->code() == CPUI_COPY || def->code() == CPUI_CAST) {
			cur = def->getIn(0);
			continue;
		}
		return nullptr;
	}
	return nullptr;
}

void collectReferencedHeaderPhis(
	const Varnode *vn,
	const BlockBasic *header,
	int depth,
	std::vector<const PcodeOp *> &out)
{
	if (!vn || depth > kMaxExprDepth || !vn->isWritten() || out.size() > 3)
		return;
	const PcodeOp *def = vn->getDef();
	if (!def)
		return;
	if (def->code() == CPUI_MULTIEQUAL && def->getParent() == header) {
		for (const PcodeOp *existing : out) {
			if (existing == def)
				return;
		}
		out.push_back(def);
		return;
	}
	for (int4 i = 0; i < def->numInput(); ++i) {
		collectReferencedHeaderPhis(def->getIn(i), header, depth + 1, out);
	}
}

/**
 * Walk pure dispatch blocks starting at \p header for state \p env.
 * Records all stepped-through dispatch blocks in \p dispatch_blocks and returns the
 * resolved target BlockBasic (or nullptr if resolution fails).
 */
const BlockBasic *traceDispatchTarget(
	const Funcdata &data,
	const BlockBasic *header,
	const StateEnv &env,
	std::unordered_set<const BlockBasic *> &dispatch_blocks)
{
	const BlockBasic *cur = header;
	std::unordered_set<const BlockBasic *> local_seen;

	for (int step = 0; step < kMaxDispatchSteps; ++step) {
		if (!cur || !local_seen.insert(cur).second)
			return nullptr;

		if (!isPureDispatchCandidate(cur, header))
			return (cur == header) ? nullptr : cur;

		const PcodeOp *last = cur->lastOp();
		if (cur->sizeOut() == 2 && last && last->code() == CPUI_CBRANCH) {
			uintb cond_val = 0;
			if (!evalExprWithState(last->getIn(1), env, 0, cond_val))
				return (cur == header) ? nullptr : cur;
			// Match Ghidra's ActionDeterminedBranch convention:
			// taken_slot = 1 when (cond != 0) != isBooleanFlip(), else 0.
			const bool take_true = ((cond_val != 0) != last->isBooleanFlip());
			const int4 next_slot = take_true ? 1 : 0;
			dispatch_blocks.insert(cur);
			cur = static_cast<const BlockBasic *>(cur->getOut(next_slot));
			continue;
		}

		if (cur->sizeOut() > 2 && last && last->code() == CPUI_BRANCHIND) {
			JumpTable *jt = data.findJumpTable(last);
			if (!jt || !jt->isRecovered() || !jt->isLabelled())
				return nullptr;
			uintb sw_val = 0;
			if (!evalExprWithState(last->getIn(0), env, 0, sw_val))
				return (cur == header) ? nullptr : cur;
			const BlockBasic *matched = nullptr;
			for (int4 s = 0; s < cur->sizeOut(); ++s) {
				const FlowBlock *out_bl = cur->getOut(s);
				const int4 nidx = jt->numIndicesByBlock(out_bl);
				for (int4 k = 0; k < nidx; ++k) {
					const int4 idx = jt->getIndexByBlock(out_bl, k);
					if (jt->getLabelByIndex(idx) == sw_val) {
						matched = static_cast<const BlockBasic *>(out_bl);
						break;
					}
				}
				if (matched)
					break;
			}
			if (!matched) {
				const int4 def_slot = jt->getDefaultBlock();
				if (def_slot >= 0 && def_slot < cur->sizeOut())
					matched = static_cast<const BlockBasic *>(cur->getOut(def_slot));
			}
			if (!matched)
				return nullptr;
			dispatch_blocks.insert(cur);
			cur = matched;
			continue;
		}

		if (cur->sizeOut() == 1 && (!last || last->code() == CPUI_BRANCH) && cur != header) {
			// Pure pass-through jump block inside a dispatch tree
			bool empty_or_branch = true;
			for (auto it = cur->beginOp(); it != cur->endOp(); ++it) {
				if ((*it)->code() != CPUI_BRANCH) {
					empty_or_branch = false;
					break;
				}
			}
			if (empty_or_branch) {
				dispatch_blocks.insert(cur);
				cur = static_cast<const BlockBasic *>(cur->getOut(0));
				continue;
			}
		}

		return (cur == header) ? nullptr : cur;
	}

	return nullptr;
}

bool isDispatcherDefaultArm(
	const BlockBasic *bb,
	std::unordered_set<const BlockBasic *> &dispatch_blocks)
{
	std::vector<const BlockBasic *> chain;
	const BlockBasic *cur = bb;
	for (int hops = 0; hops < 6 && cur; ++hops) {
		if (dispatch_blocks.find(cur) != dispatch_blocks.end()) {
			for (const BlockBasic *c : chain)
				dispatch_blocks.insert(c);
			return true;
		}
		if (hasSideEffectOp(cur) || cur->sizeIn() != 1)
			return false;
		chain.push_back(cur);
		cur = static_cast<const BlockBasic *>(cur->getIn(0));
	}
	return false;
}

void tryStateTuple(
	const Funcdata &data,
	const BlockBasic *header,
	const PcodeOp *const *state_phis,
	int state_count,
	DeflattenPlan &best)
{
	StateEnv sym_env;
	sym_env.count = state_count;
	for (int k = 0; k < state_count; ++k) {
		const Varnode *sv = state_phis[k]->getOut();
		if (!sv)
			return;
		const int4 sz = sv->getSize();
		if (sz != 1 && sz != 2 && sz != 4 && sz != 8)
			return;
		sym_env.vns[k] = sv;
		sym_env.vals[k] = 0;
	}

	struct PendingEdge {
		const BlockBasic *pred;
		const BlockBasic *edge_dst;
		const Varnode *vns[kMaxStateVars];
		int depth;
	};
	struct ResolvedEdge {
		const BlockBasic *pred;
		const BlockBasic *edge_dst;
		uintb vals[kMaxStateVars];
	};

	std::vector<PendingEdge> queue;
	const int4 nin = header->sizeIn();
	queue.reserve(nin);
	for (int4 i = 0; i < nin; ++i) {
		PendingEdge pe;
		pe.pred = static_cast<const BlockBasic *>(header->getIn(i));
		pe.edge_dst = header;
		for (int k = 0; k < state_count; ++k)
			pe.vns[k] = state_phis[k]->getIn(i);
		pe.depth = 0;
		queue.push_back(pe);
	}

	std::vector<ResolvedEdge> resolved_edges;
	std::vector<const BlockBasic *> self_loop_preds;
	std::unordered_set<const BlockBasic *> collector_blocks;

	for (size_t qi = 0; qi < queue.size(); ++qi) {
		if (queue.size() > static_cast<size_t>(kMaxDispatcherInEdges) * 2)
			return;
		const PendingEdge pe = queue[qi];
		if (!pe.pred || pe.pred == header)
			return;

		uintb cvals[kMaxStateVars] = { 0, 0 };
		bool all_const = true;
		for (int k = 0; k < state_count; ++k) {
			if (!evalConstOnly(pe.vns[k], cvals[k])) {
				all_const = false;
				break;
			}
		}
		if (all_const) {
			ResolvedEdge re;
			re.pred = pe.pred;
			re.edge_dst = pe.edge_dst;
			for (int k = 0; k < state_count; ++k)
				re.vals[k] = cvals[k];
			resolved_edges.push_back(re);
			continue;
		}

		// Check whether this edge is a dispatcher self-loop / unmatched default arm
		// (state values depend purely on header's state variables).
		bool all_pure_of_header = true;
		for (int k = 0; k < state_count; ++k) {
			uintb dummy = 0;
			if (!evalExprWithState(pe.vns[k], sym_env, 0, dummy)) {
				all_pure_of_header = false;
				break;
			}
		}
		if (all_pure_of_header) {
			self_loop_preds.push_back(pe.pred);
			continue;
		}

		// Expand pure single-out collector / loop-latch / cmov-merge blocks.
		if (pe.depth >= kMaxCollectorDepth || pe.pred->isEntryPoint() ||
			pe.pred->sizeOut() != 1 || pe.pred->getOut(0) != pe.edge_dst ||
			pe.pred->sizeIn() < 1 || pe.pred->sizeIn() > kMaxDispatcherInEdges ||
			hasSideEffectOp(pe.pred)) {
			return;
		}
		if (collector_blocks.find(pe.pred) != collector_blocks.end())
			return;

		const PcodeOp *local_phis[kMaxStateVars] = { nullptr, nullptr };
		bool stepped_any = false;
		for (int k = 0; k < state_count; ++k) {
			uintb dummy = 0;
			if (evalConstOnly(pe.vns[k], dummy))
				continue;
			const PcodeOp *lp = findLocalPhiForVarnode(pe.vns[k], pe.pred);
			if (lp) {
				if (lp->numInput() != pe.pred->sizeIn())
					return;
				local_phis[k] = lp;
				stepped_any = true;
			} else if (pe.vns[k]->isWritten() && pe.vns[k]->getDef() &&
				pe.vns[k]->getDef()->getParent() == pe.pred) {
				// Defined by a non-phi, non-copy op inside pred (cannot peel cleanly).
				return;
			}
		}
		if (!stepped_any && pe.pred->sizeIn() != 1)
			return;

		collector_blocks.insert(pe.pred);
		for (int4 j = 0; j < pe.pred->sizeIn(); ++j) {
			PendingEdge child;
			child.pred = static_cast<const BlockBasic *>(pe.pred->getIn(j));
			child.edge_dst = pe.pred;
			for (int k = 0; k < state_count; ++k)
				child.vns[k] = local_phis[k] ? local_phis[k]->getIn(j) : pe.vns[k];
			child.depth = pe.depth + 1;
			queue.push_back(child);
		}
	}

	if (resolved_edges.size() < 2)
		return;

	std::unordered_set<const BlockBasic *> dispatch_blocks;
	std::unordered_set<const BlockBasic *> unique_targets;
	struct EdgeKey {
		const BlockBasic *pred;
		const BlockBasic *old_dst;
		bool operator==(const EdgeKey &o) const { return pred == o.pred && old_dst == o.old_dst; }
	};
	struct EdgeKeyHash {
		size_t operator()(const EdgeKey &k) const
		{
			return std::hash<const void *>()(k.pred) ^ (std::hash<const void *>()(k.old_dst) << 1);
		}
	};
	std::unordered_map<EdgeKey, const BlockBasic *, EdgeKeyHash> edge_to_target;
	std::vector<DeflattenEdgeRedirect> redirects;
	redirects.reserve(resolved_edges.size());

	for (const auto &re : resolved_edges) {
		StateEnv env = sym_env;
		for (int k = 0; k < state_count; ++k)
			env.vals[k] = re.vals[k];
		const BlockBasic *target = traceDispatchTarget(data, header, env, dispatch_blocks);
		if (!target || target == header || collector_blocks.find(target) != collector_blocks.end())
			return;
		EdgeKey ek{ re.pred, re.edge_dst };
		auto pit = edge_to_target.find(ek);
		if (pit != edge_to_target.end()) {
			if (pit->second != target)
				return;
			continue;
		}
		edge_to_target.emplace(ek, target);
		unique_targets.insert(target);

		Address pred_op_addr;
		if (re.pred->lastOp())
			pred_op_addr = re.pred->lastOp()->getAddr();
		else if (re.pred->firstOp())
			pred_op_addr = re.pred->firstOp()->getAddr();
		Address pred_parent_start;
		int4 pred_parent_out_slot = -1;
		if (re.pred->getStart().isInvalid() && re.pred->sizeIn() == 1) {
			const BlockBasic *p = static_cast<const BlockBasic *>(re.pred->getIn(0));
			if (p && !p->getStart().isInvalid()) {
				pred_parent_start = p->getStart();
				pred_parent_out_slot = p->getOutIndex(re.pred);
			}
		}
		if (re.edge_dst->getStart().isInvalid())
			return;
		redirects.push_back(DeflattenEdgeRedirect{
			re.pred->getStart(),
			re.pred->getStop(),
			pred_op_addr,
			pred_parent_start,
			pred_parent_out_slot,
			re.edge_dst->getStart(),
			target->getStart(),
		});
	}

	if (unique_targets.size() < 2 || dispatch_blocks.empty())
		return;

	// Validate every deferred self-loop predecessor belongs strictly to the dispatch tree's
	// unmatched default arm (so bypassing the dispatcher kills it cleanly).
	for (const BlockBasic *sp : self_loop_preds) {
		if (!isDispatcherDefaultArm(sp, dispatch_blocks))
			return;
	}

	std::unordered_set<const BlockBasic *> skipped_blocks = dispatch_blocks;
	for (const BlockBasic *cb : collector_blocks)
		skipped_blocks.insert(cb);

	// Soundness: no real predecessor or resolved target may be inside skipped_blocks,
	// and no skipped block may compute a non-phi value used outside skipped_blocks.
	for (const auto &kv : edge_to_target) {
		if (skipped_blocks.find(kv.first.pred) != skipped_blocks.end() ||
			skipped_blocks.find(kv.second) != skipped_blocks.end()) {
			return;
		}
	}
	for (const BlockBasic *sb : skipped_blocks) {
		if (!allNonPhiOutputsLocalTo(sb, state_phis, state_count, skipped_blocks))
			return;
	}

	if (redirects.size() > best.redirects.size()) {
		best.header_start = header->getStart();
		best.redirects = std::move(redirects);
	}
}

} // namespace

DeflattenPlan analyzeDeflattenPlan(Funcdata &data)
{
	DeflattenPlan best;
	const BlockGraph &graph = data.getBasicBlocks();
	if (graph.getSize() < 4)
		return best;

	for (int4 bi = 0; bi < graph.getSize(); ++bi) {
		const BlockBasic *header = static_cast<const BlockBasic *>(graph.getBlock(bi));
		if (!header || header->isEntryPoint())
			continue;
		const int4 nin = header->sizeIn();
		if (nin < 2 || nin > kMaxDispatcherInEdges)
			continue;
		if (!isPureDispatchCandidate(header, header))
			continue;

		// Require at least one loop back-edge into header.
		bool has_backedge = false;
		for (int4 i = 0; i < nin; ++i) {
			if (dominates(header, header->getIn(i))) {
				has_backedge = true;
				break;
			}
		}
		if (!has_backedge)
			continue;

		std::vector<const PcodeOp *> header_phis;
		for (auto oit = header->beginOp(); oit != header->endOp(); ++oit) {
			const PcodeOp *phi = *oit;
			if (phi->code() != CPUI_MULTIEQUAL)
				break;
			if (phi->numInput() != nin)
				continue;
			header_phis.push_back(phi);
		}
		if (header_phis.empty())
			continue;

		// Pass 1: single state variable (standard OLLVM -fla).
		const size_t before_count = best.redirects.size();
		for (const PcodeOp *phi : header_phis) {
			const PcodeOp *arr[1] = { phi };
			tryStateTuple(data, header, arr, 1, best);
		}

		// Pass 2: 2-variable state encoding (e.g. XOR-split state u = s1 ^ s2)
		// scoped to the pair directly referenced by header's branch condition.
		if (best.redirects.size() == before_count && header_phis.size() >= 2) {
			const PcodeOp *last = header->lastOp();
			if (last && (last->code() == CPUI_CBRANCH || last->code() == CPUI_BRANCHIND)) {
				const Varnode *cond = (last->code() == CPUI_CBRANCH) ? last->getIn(1) : last->getIn(0);
				std::vector<const PcodeOp *> ref_phis;
				collectReferencedHeaderPhis(cond, header, 0, ref_phis);
				if (ref_phis.size() == 2 &&
					ref_phis[0]->numInput() == nin && ref_phis[1]->numInput() == nin) {
					const PcodeOp *arr[2] = { ref_phis[0], ref_phis[1] };
					tryStateTuple(data, header, arr, 2, best);
				}
			}
		}
	}

	return best;
}

bool applyDeflattenPlan(Funcdata &data, const DeflattenPlan &plan)
{
	if (plan.empty())
		return false;

	const BlockGraph &graph = data.getBasicBlocks();

	std::unordered_map<uintb, std::vector<BlockBasic *>> blocks_by_start;
	std::vector<BlockBasic *> invalid_start_blocks;
	blocks_by_start.reserve(static_cast<size_t>(graph.getSize()));
	for (int4 i = 0; i < graph.getSize(); ++i) {
		BlockBasic *bb = static_cast<BlockBasic *>(graph.getBlock(i));
		if (!bb)
			continue;
		if (bb->getStart().isInvalid())
			invalid_start_blocks.push_back(bb);
		else
			blocks_by_start[bb->getStart().getOffset()].push_back(bb);
	}

	auto findBlockByStart = [&](const Address &addr) -> BlockBasic * {
		if (addr.isInvalid())
			return nullptr;
		auto it = blocks_by_start.find(addr.getOffset());
		if (it == blocks_by_start.end())
			return nullptr;
		for (BlockBasic *bb : it->second) {
			if (bb->getStart() == addr)
				return bb;
		}
		return nullptr;
	};

	BlockBasic *header = findBlockByStart(plan.header_start);
	if (!header)
		return false;

	struct ResolvedRedirect {
		BlockBasic *src = nullptr;
		BlockBasic *old_dst = nullptr;
		BlockBasic *new_dst = nullptr;
		int4 out_slot = -1;
	};

	std::vector<ResolvedRedirect> resolved;
	resolved.reserve(plan.redirects.size());

	std::unordered_set<uintb> plan_endpoints;
	for (const auto &r : plan.redirects) {
		if (!r.src_start.isInvalid())
			plan_endpoints.insert(r.src_start.getOffset());
		if (!r.new_dst_start.isInvalid())
			plan_endpoints.insert(r.new_dst_start.getOffset());
	}

	auto reachesThroughPureJumps = [&](BlockBasic *from, const BlockBasic *target) -> bool {
		const BlockBasic *cur = from;
		for (int hops = 0; hops < 6 && cur; ++hops) {
			if (cur == target)
				return true;
			if (cur->sizeOut() != 1)
				return false;
			if (!cur->getStart().isInvalid() && plan_endpoints.count(cur->getStart().getOffset()))
				return false;
			int op_count = 0;
			bool ok_bridge = true;
			for (auto it = cur->beginOp(); it != cur->endOp(); ++it) {
				const OpCode opc = (*it)->code();
				if (opc == CPUI_CALL || opc == CPUI_CALLIND || opc == CPUI_CALLOTHER ||
					opc == CPUI_RETURN || opc == CPUI_LOAD || opc == CPUI_NEW ||
					opc == CPUI_INSERT || ++op_count > 8) {
					ok_bridge = false;
					break;
				}
			}
			if (!ok_bridge)
				return false;
			cur = static_cast<const BlockBasic *>(cur->getOut(0));
		}
		return false;
	};

	auto findOutSlotReaching = [&](BlockBasic *bb, const BlockBasic *target, BlockBasic *&direct_dst_out) -> int4 {
		int4 found_slot = -1;
		int count = 0;
		for (int4 s = 0; s < bb->sizeOut(); ++s) {
			BlockBasic *out_bb = static_cast<BlockBasic *>(bb->getOut(s));
			if (reachesThroughPureJumps(out_bb, target)) {
				found_slot = s;
				direct_dst_out = out_bb;
				count++;
			}
		}
		return (count == 1) ? found_slot : -1;
	};

	// Phase 1: fail-closed validation — every redirect must match uniquely before mutating CFG.
	for (const auto &r : plan.redirects) {
		BlockBasic *old_dst = r.old_dst_start.isInvalid() ? header : findBlockByStart(r.old_dst_start);
		BlockBasic *new_dst = findBlockByStart(r.new_dst_start);
		if (!old_dst || !new_dst || new_dst == header || new_dst == old_dst)
			return false;

		BlockBasic *src = nullptr;
		BlockBasic *fallback_src = nullptr;
		int fallback_count = 0;

		if (!r.src_start.isInvalid()) {
			auto it = blocks_by_start.find(r.src_start.getOffset());
			if (it != blocks_by_start.end()) {
				for (BlockBasic *bb : it->second) {
					BlockBasic *tmp_direct = nullptr;
					if (bb->getStart() != r.src_start || findOutSlotReaching(bb, old_dst, tmp_direct) < 0)
						continue;
					if (bb->getStop() == r.src_stop) {
						src = bb;
					} else {
						fallback_src = bb;
						fallback_count++;
					}
				}
			}
		} else {
			for (BlockBasic *bb : invalid_start_blocks) {
				BlockBasic *tmp_direct = nullptr;
				if (findOutSlotReaching(bb, old_dst, tmp_direct) < 0)
					continue;
				// Intra-instruction sub-block (e.g. cmov true arm): match by parent + slot or op addr.
				if (!r.src_parent_start.isInvalid() && r.src_parent_out_slot >= 0 && bb->sizeIn() == 1) {
					const BlockBasic *p = static_cast<const BlockBasic *>(bb->getIn(0));
					if (p && p->getStart() == r.src_parent_start && p->getOutIndex(bb) == r.src_parent_out_slot) {
						src = bb;
					}
				} else if (!r.src_op_addr.isInvalid()) {
					const PcodeOp *op = bb->lastOp() ? bb->lastOp() : bb->firstOp();
					if (op && op->getAddr() == r.src_op_addr) {
						fallback_src = bb;
						fallback_count++;
					}
				}
			}
		}
		if (!src && fallback_count == 1)
			src = fallback_src;
		if (!src || src == header || src == old_dst)
			return false;

		BlockBasic *direct_old_dst = nullptr;
		int4 slot = findOutSlotReaching(src, old_dst, direct_old_dst);
		if (slot < 0 || !direct_old_dst || new_dst == direct_old_dst)
			return false;
		if (src->sizeOut() != 1 && src->sizeOut() != 2)
			return false;
		if (src->sizeOut() == 2) {
			PcodeOp *last = src->lastOp();
			if (!last || last->code() != CPUI_CBRANCH)
				return false;
		}
		resolved.push_back(ResolvedRedirect{ src, direct_old_dst, new_dst, slot });
	}

	// Phase 2: rewrite raw pre-SSA CFG edges.
	for (const auto &rr : resolved) {
		BlockBasic *src = rr.src;
		BlockBasic *old_dst = rr.old_dst;
		BlockBasic *new_dst = rr.new_dst;
		PcodeOp *last = src->lastOp();
		if (src->sizeOut() == 1) {
			if (src->getOut(0) != old_dst)
				continue;
			if (last && last->code() == CPUI_BRANCH) {
				data.opSetInput(last, data.newCodeRef(new_dst->getStart()), 0);
			} else {
				Address br_addr = !src->getStop().isInvalid()
					? src->getStop()
					: (last ? last->getAddr()
						: (src->firstOp() ? src->firstOp()->getAddr() : old_dst->getStart()));
				PcodeOp *br = data.newOp(1, br_addr);
				data.opSetOpcode(br, CPUI_BRANCH);
				data.opSetInput(br, data.newCodeRef(new_dst->getStart()), 0);
				data.opInsertEnd(br, src);
			}
			data.switchEdge(src, old_dst, new_dst);
		} else if (src->sizeOut() == 2) {
			// Recompute current slot in case a prior redirect touched this block.
			int4 slot = -1;
			for (int4 s = 0; s < 2; ++s) {
				if (src->getOut(s) == old_dst) {
					slot = s;
					break;
				}
			}
			if (slot < 0)
				continue;
			if (src->getOut(1 - slot) == new_dst) {
				// Avoid creating duplicate outgoing edges to the same successor.
				data.removeBranch(src, slot);
				continue;
			}
			if (slot == 1 && last && last->code() == CPUI_CBRANCH) {
				data.opSetInput(last, data.newCodeRef(new_dst->getStart()), 0);
			}
			data.switchEdge(src, old_dst, new_dst);
		}
	}

	return true;
}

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
		if (!evalExprWithState(def->getIn(i), empty, 0, val, &data))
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
		if (!spc || !arch || spc->getType() != IPTR_PROCESSOR || spc == arch->getStackSpace())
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

const BlockBasic *lookupLabelTarget(const JumpTable *jt, const BlockBasic *bb, uintb label_val)
{
	const BlockBasic *matched = nullptr;
	for (int4 s = 0; s < bb->sizeOut(); ++s) {
		const FlowBlock *out_bl = bb->getOut(s);
		const int4 nidx = jt->numIndicesByBlock(out_bl);
		for (int4 k = 0; k < nidx; ++k) {
			const int4 idx = jt->getIndexByBlock(out_bl, k);
			if (jt->getLabelByIndex(idx) == label_val) {
				if (matched && matched != out_bl)
					return nullptr;
				matched = static_cast<const BlockBasic *>(out_bl);
			}
		}
	}
	if (!matched) {
		const int4 def_slot = jt->getDefaultBlock();
		if (def_slot >= 0 && def_slot < bb->sizeOut())
			matched = static_cast<const BlockBasic *>(bb->getOut(def_slot));
	}
	return matched;
}

} // namespace

int4 ActionDeobfIndirectBranch::apply(Funcdata &data)
{
	if (total_rewrites >= max_rewrites || data.isJumptableRecoveryOn())
		return 0;

	// Note: Funcdata::beginOp(CPUI_BRANCHIND) is unsupported by PcodeOpBank and
	// always returns an empty range; collect BRANCHIND ops via JumpTable list.
	std::vector<PcodeOp *> branchinds;
	branchinds.reserve(static_cast<size_t>(data.numJumpTables()));
	for (int4 i = 0; i < data.numJumpTables(); ++i) {
		JumpTable *jt = data.getJumpTable(i);
		PcodeOp *op = jt ? jt->getIndirectOp() : nullptr;
		if (op && !op->isDead() && op->code() == CPUI_BRANCHIND)
			branchinds.push_back(op);
	}

	for (PcodeOp *op : branchinds) {
		if (total_rewrites >= max_rewrites)
			break;
		if (!op || op->isDead() || op->code() != CPUI_BRANCHIND ||
			op->numInput() != 1 || op->isBooleanFlip())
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
		if (!jt)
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
		if (!evalExprWithState(sw_vn, env0, 0, res0, &data) ||
			!evalExprWithState(sw_vn, env1, 0, res1, &data) ||
			res0 == res1)
			continue;

		const BlockBasic *dst0 = nullptr;
		const BlockBasic *dst1 = nullptr;
		if (jt->isLabelled()) {
			dst0 = lookupLabelTarget(jt, bb, res0);
			dst1 = lookupLabelTarget(jt, bb, res1);
		}
		if (!dst0 || !dst1 || dst0 == dst1 ||
			!((dst0 == out0 && dst1 == out1) || (dst0 == out1 && dst1 == out0))) {
			// Fallback for unlabelled or direct target-address expressions.
			const uintb a0 = out0->getStart().getOffset();
			const uintb a1 = out1->getStart().getOffset();
			if (res0 == a0 && res1 == a1) {
				dst0 = out0;
				dst1 = out1;
			} else if (res0 == a1 && res1 == a0) {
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

		data.opSetOpcode(op, CPUI_CBRANCH);
		data.opSetInput(op, data.newCodeRef(out1->getStart()), 0);
		data.opInsertInput(op, cond_vn, 1);
		data.removeJumpTable(jt);
		data.getStructure().clear();
		count += 1;
		total_rewrites += 1;
	}

	return 0;
}

} // namespace rz_ghidra_deobf
