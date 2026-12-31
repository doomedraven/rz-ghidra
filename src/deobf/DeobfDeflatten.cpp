// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

#include "DeobfDeflatten.h"

#include <block.hh>
#include <jumptable.hh>
#include <op.hh>
#include <varnode.hh>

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

bool evalExprWithState(const Varnode *vn, const StateEnv &env, int depth, uintb &out)
{
	if (!vn || depth > kMaxExprDepth)
		return false;
	if (vn->isConstant()) {
		out = vn->getOffset() & maskForSize(vn->getSize());
		return true;
	}
	for (int k = 0; k < env.count; ++k) {
		if (env.vns[k] && vn == env.vns[k]) {
			out = env.vals[k] & maskForSize(vn->getSize());
			return true;
		}
	}
	if (!vn->isWritten())
		return false;
	const PcodeOp *def = vn->getDef();
	if (!def)
		return false;
	const int4 out_sz = vn->getSize();
	const uintb out_mask = maskForSize(out_sz);

	switch (def->code()) {
	case CPUI_COPY:
	case CPUI_CAST: {
		uintb a = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a))
			return false;
		out = a & out_mask;
		return true;
	}
	case CPUI_INT_ZEXT: {
		uintb a = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a))
			return false;
		out = a & out_mask;
		return true;
	}
	case CPUI_INT_SEXT: {
		uintb a = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a))
			return false;
		out = static_cast<uintb>(signExtend(a, def->getIn(0)->getSize())) & out_mask;
		return true;
	}
	case CPUI_SUBPIECE: {
		if (!def->getIn(1)->isConstant())
			return false;
		uintb a = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a))
			return false;
		uintb trunc_bytes = def->getIn(1)->getOffset();
		if (trunc_bytes >= 8) {
			out = 0;
			return true;
		}
		out = (a >> (trunc_bytes * 8)) & out_mask;
		return true;
	}
	case CPUI_BOOL_NEGATE: {
		uintb a = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a))
			return false;
		out = (a == 0) ? 1 : 0;
		return true;
	}
	case CPUI_INT_NEGATE: {
		uintb a = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a))
			return false;
		out = (~a) & out_mask;
		return true;
	}
	case CPUI_INT_2COMP: {
		uintb a = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a))
			return false;
		out = (0 - a) & out_mask;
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
		uintb a = 0, b = 0;
		if (!evalExprWithState(def->getIn(0), env, depth + 1, a) ||
			!evalExprWithState(def->getIn(1), env, depth + 1, b))
			return false;
		const int4 in_sz = def->getIn(0)->getSize();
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

	auto findBlockByStart = [&](const Address &addr) -> BlockBasic * {
		if (addr.isInvalid())
			return nullptr;
		for (int4 i = 0; i < graph.getSize(); ++i) {
			BlockBasic *bb = static_cast<BlockBasic *>(graph.getBlock(i));
			if (bb && bb->getStart() == addr)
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

		for (int4 i = 0; i < graph.getSize(); ++i) {
			BlockBasic *bb = static_cast<BlockBasic *>(graph.getBlock(i));
			BlockBasic *tmp_direct = nullptr;
			if (!bb || findOutSlotReaching(bb, old_dst, tmp_direct) < 0)
				continue;
			if (!r.src_start.isInvalid()) {
				if (bb->getStart() == r.src_start) {
					if (bb->getStop() == r.src_stop) {
						src = bb;
					} else {
						fallback_src = bb;
						fallback_count++;
					}
				}
			} else if (bb->getStart().isInvalid()) {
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
		} else {
			// sizeOut() == 2 with CPUI_CBRANCH
			if (rr.out_slot == 1 && last && last->code() == CPUI_CBRANCH) {
				data.opSetInput(last, data.newCodeRef(new_dst->getStart()), 0);
			}
			data.switchEdge(src, old_dst, new_dst);
		}
	}

	return true;
}

} // namespace rz_ghidra_deobf
