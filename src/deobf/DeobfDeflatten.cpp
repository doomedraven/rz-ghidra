// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

#include "DeobfDeflatten.h"
#include "DeobfExprEval.h"

#include <architecture.hh>
#include <block.hh>
#include <database.hh>
#include <fspec.hh>
#include <jumptable.hh>
#include <op.hh>
#include <translate.hh>
#include <varnode.hh>

#include <cstdint>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace ghidra;

namespace rz_ghidra_deobf {

namespace {

constexpr int kMaxDispatchSteps = 64;
constexpr int kMaxCollectorDepth = 3;
constexpr int4 kMaxDispatcherInEdges = 512;

bool rangesOverlap(const Address &a_addr, int4 a_sz, const Address &b_addr, int4 b_sz)
{
	if (a_sz <= 0 || b_sz <= 0 || a_addr.isInvalid() || b_addr.isInvalid())
		return false;
	if (a_addr.getSpace() != b_addr.getSpace())
		return false;
	const uintb a_off = a_addr.getOffset();
	const uintb b_off = b_addr.getOffset();
	const uintb a_span = static_cast<uintb>(a_sz - 1);
	const uintb b_span = static_cast<uintb>(b_sz - 1);
	const uintb max_u = ~static_cast<uintb>(0);
	const uintb a_end = (a_off > max_u - a_span) ? max_u : (a_off + a_span);
	const uintb b_end = (b_off > max_u - b_span) ? max_u : (b_off + b_span);
	return a_off <= b_end && b_off <= a_end;
}

bool dominates(const FlowBlock *dom, const FlowBlock *node, int4 max_steps)
{
	const FlowBlock *cur = node;
	for (int4 guard = 0; cur && guard <= max_steps; ++guard) {
		if (cur == dom)
			return true;
		cur = cur->getImmedDom();
	}
	return false;
}

bool hasForbiddenVarnodeOutput(const Varnode *out)
{
	return out && (out->isPersist() || out->isVolatile() || out->isAddrForce() || out->isStackStore());
}

bool hasVolatileInput(const PcodeOp *op)
{
	if (!op)
		return false;
	for (int4 i = 0; i < op->numInput(); ++i) {
		const Varnode *in = op->getIn(i);
		if (in && in->isVolatile())
			return true;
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
		if (hasForbiddenVarnodeOutput(op->getOut()) || hasVolatileInput(op))
			return true;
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
		if (hasVolatileInput(op))
			return false;
		const OpCode opc = op->code();
		if (opc == CPUI_MULTIEQUAL || opc == CPUI_INDIRECT || op->isBranch())
			continue;
		const Varnode *out = op->getOut();
		if (!out)
			continue;
		if (hasForbiddenVarnodeOutput(out))
			return false;
		// Ghidra SSA may insert same-storage COPY/CAST of a block-local MULTIEQUAL
		// (value pass-through); only exempt when storage address and size match
		// identically so register-to-register moves are never silently dropped.
		if ((opc == CPUI_COPY || opc == CPUI_CAST) && op->getIn(0) && op->getIn(0)->isWritten()) {
			const Varnode *in0 = op->getIn(0);
			const PcodeOp *in_def = in0->getDef();
			if (in_def && in_def->code() == CPUI_MULTIEQUAL && in_def->getParent() == bb &&
				out->getAddr() == in0->getAddr() && out->getSize() == in0->getSize())
				continue;
		}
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
			if (!evalExprWithState(last->getIn(1), env, cond_val))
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
			if (!evalExprWithState(last->getIn(0), env, sw_val))
				return (cur == header) ? nullptr : cur;
			const BlockBasic *matched = lookupJumpTableTarget(jt, cur, sw_val);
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
		if (cur->isEntryPoint() || hasSideEffectOp(cur) || cur->sizeIn() != 1)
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
	if (!header || header->isEntryPoint() || header->getStart().isInvalid())
		return;

	StateEnv sym_env;
	sym_env.count = state_count;
	for (int k = 0; k < state_count; ++k) {
		const Varnode *sv = state_phis[k]->getOut();
		if (!sv || sv->getAddr().isInvalid())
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
			if (!evalExprWithState(pe.vns[k], sym_env, dummy)) {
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
		if (!target || target == header || target->isEntryPoint() ||
			target->getStart().isInvalid() || collector_blocks.find(target) != collector_blocks.end())
			return;
		if (re.edge_dst->isEntryPoint() || re.edge_dst->getStart().isInvalid())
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
				int4 slot = p->getOutIndex(re.pred);
				// Normalize Pass 1 branch slot back to raw pre-SSA fallthru/taken ordering.
				if (p->sizeOut() == 2 && p->lastOp() && p->lastOp()->isFallthruTrue()) {
					slot = 1 - slot;
				}
				pred_parent_out_slot = slot;
			}
		}
		redirects.push_back(DeflattenEdgeRedirect{
			re.pred->getStart(),
			re.pred->getStop(),
			pred_op_addr,
			pred_parent_start,
			pred_parent_out_slot,
			re.pred->isEntryPoint(),
			re.edge_dst->getStart(),
			re.edge_dst->getStop(),
			target->getStart(),
			target->getStop(),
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
	// every skipped block must have a valid non-entry address range for Pass 2 pre-SSA
	// verification, and no skipped block may compute a non-phi value used outside skipped_blocks.
	for (const auto &kv : edge_to_target) {
		if (skipped_blocks.find(kv.first.pred) != skipped_blocks.end() ||
			skipped_blocks.find(kv.second) != skipped_blocks.end()) {
			return;
		}
	}
	for (const BlockBasic *sb : skipped_blocks) {
		if (!sb || sb->isEntryPoint() || sb->getStart().isInvalid())
			return;
		if (!allNonPhiOutputsLocalTo(sb, state_phis, state_count, skipped_blocks))
			return;
	}

	// Track each state variable's storage and whether it has uses outside skipped_blocks.
	// If a state variable is used outside skipped_blocks, no skipped block may write to
	// storage overlapping it.
	std::vector<DeflattenStateStorage> state_storages;
	state_storages.reserve(static_cast<size_t>(state_count));
	for (int k = 0; k < state_count; ++k) {
		const Varnode *sv = state_phis[k]->getOut();
		std::unordered_set<const Varnode *> visited;
		const bool only_local = usedOnlyBySkippedOrStatePhis(sv, state_phis, state_count, skipped_blocks, visited, 0);
		const bool live_outside = !only_local;
		if (live_outside) {
			for (const BlockBasic *sb : skipped_blocks) {
				for (auto oit = sb->beginOp(); oit != sb->endOp(); ++oit) {
					const PcodeOp *op = *oit;
					const OpCode opc = op->code();
					if (opc == CPUI_MULTIEQUAL || opc == CPUI_INDIRECT || op->isBranch())
						continue;
					const Varnode *out = op->getOut();
					if (out && rangesOverlap(out->getAddr(), out->getSize(), sv->getAddr(), sv->getSize()))
						return;
				}
			}
		}
		state_storages.push_back(DeflattenStateStorage{ sv->getAddr(), sv->getSize(), live_outside });
	}

	if (redirects.size() > best.redirects.size()) {
		best.header_start = header->getStart();
		best.header_stop = header->getStop();
		best.state_storages = std::move(state_storages);
		best.skipped_blocks.clear();
		best.skipped_blocks.reserve(skipped_blocks.size());
		for (const BlockBasic *sb : skipped_blocks) {
			best.skipped_blocks.push_back(DeflattenBlockKey{ sb->getStart(), sb->getStop() });
		}
		best.redirects = std::move(redirects);
	}
}

struct WrittenStorage {
	Address addr;
	int4 size = 0;
	bool is_flag = false;

	bool operator==(const WrittenStorage &o) const
	{
		return addr == o.addr && size == o.size && is_flag == o.is_flag;
	}
};

struct WrittenStorageHash {
	size_t operator()(const WrittenStorage &w) const
	{
		size_t h = std::hash<const void *>()(w.addr.getSpace());
		h ^= std::hash<uintb>()(w.addr.getOffset()) + 0x9e3779b9 + (h << 6) + (h >> 2);
		h ^= static_cast<size_t>(w.size) << 1;
		h ^= static_cast<size_t>(w.is_flag);
		return h;
	}
};

struct PreSsaChecker {
	const Funcdata &data;
	Architecture *arch = nullptr;
	AddrSpace *reg_space = nullptr;
	AddrSpace *data_space = nullptr;
	AddrSpace *code_space = nullptr;
	AddrSpace *stack_space = nullptr;
	const std::vector<DeflattenStateStorage> &state_storages;
	std::vector<VarnodeData> stack_bases;
	std::unordered_set<uintb> standalone_flag_offsets;

	PreSsaChecker(const Funcdata &fd, const std::vector<DeflattenStateStorage> &states)
		: data(fd), state_storages(states)
	{
		arch = fd.getArch();
		if (!arch)
			return;
		reg_space = arch->getSpaceByName("register");
		data_space = arch->getDefaultDataSpace();
		code_space = arch->getDefaultCodeSpace();
		stack_space = arch->getStackSpace();
		if (stack_space) {
			for (int4 i = 0; i < stack_space->numSpacebase(); ++i) {
				stack_bases.push_back(stack_space->getSpacebase(i));
			}
		}

		// Identify standalone 1-byte CPU flag / condition-code registers (registers in
		// register space of size 1 not overlapped by any larger register, and not ABI
		// input/output/unaffected/persistent/volatile storage).
		if (reg_space && arch->translate) {
			std::map<VarnodeData, std::string> regs;
			arch->translate->getAllRegisters(regs);
			std::vector<VarnodeData> large_regs;
			std::vector<VarnodeData> byte_regs;
			for (const auto &kv : regs) {
				const VarnodeData &vd = kv.first;
				if (vd.space != reg_space)
					continue;
				if (vd.size > 1)
					large_regs.push_back(vd);
				else if (vd.size == 1)
					byte_regs.push_back(vd);
			}
			const FuncProto &proto = data.getFuncProto();
			for (const VarnodeData &br : byte_regs) {
				bool overlaps_large = false;
				for (const VarnodeData &lr : large_regs) {
					if (rangesOverlap(Address(reg_space, br.offset), 1, Address(reg_space, lr.offset), static_cast<int4>(lr.size))) {
						overlaps_large = true;
						break;
					}
				}
				if (overlaps_large)
					continue;
				const Address flag_addr(reg_space, br.offset);
				if (arch->symboltab) {
					const uint4 prop = arch->symboltab->getProperty(flag_addr);
					if ((prop & (Varnode::volatil | Varnode::persist)) != 0)
						continue;
				}
				if (isStackPointerOverlap(flag_addr, 1))
					continue;
				const uint4 eff = proto.hasEffect(flag_addr, 1);
				if (eff == EffectRecord::unaffected || eff == EffectRecord::return_address)
					continue;
				if (proto.characterizeAsOutput(flag_addr, 1) != ParamEntry::no_containment ||
					proto.characterizeAsInputParam(flag_addr, 1) != ParamEntry::no_containment)
					continue;
				standalone_flag_offsets.insert(br.offset);
			}
		}
	}

	bool isStackPointerOverlap(const Address &addr, int4 sz) const
	{
		for (const VarnodeData &sb : stack_bases) {
			if (rangesOverlap(addr, sz, Address(sb.space, sb.offset), static_cast<int4>(sb.size)))
				return true;
		}
		return false;
	}

	bool hasVolatileOrPersistBytes(const Address &addr, int4 sz, uint4 mask) const
	{
		if (!arch || !arch->symboltab || addr.isInvalid() || sz <= 0)
			return true;
		AddrSpace *spc = addr.getSpace();
		const uintb off = addr.getOffset();
		const uintb max_u = ~static_cast<uintb>(0);
		if (off > max_u - static_cast<uintb>(sz - 1))
			return true;
		for (int4 k = 0; k < sz; ++k) {
			const uint4 prop = arch->symboltab->getProperty(Address(spc, off + static_cast<uintb>(k)));
			if ((prop & mask) != 0)
				return true;
		}
		return false;
	}

	bool matchesWritableStateStorage(const Address &addr, int4 sz) const
	{
		for (const DeflattenStateStorage &st : state_storages) {
			if (!rangesOverlap(addr, sz, st.addr, st.size))
				continue;
			// Never allow bypassing a write to a state register that is live outside skipped_blocks.
			if (st.live_outside)
				return false;
			return true;
		}
		return false;
	}

	bool checkBlockPure(const BlockBasic *bb, std::vector<WrittenStorage> &writes_out) const
	{
		if (!bb || !arch)
			return false;
		for (auto it = bb->beginOp(); it != bb->endOp(); ++it) {
			const PcodeOp *op = *it;
			switch (op->code()) {
			case CPUI_STORE:
			case CPUI_LOAD:
			case CPUI_CALL:
			case CPUI_CALLIND:
			case CPUI_CALLOTHER:
			case CPUI_RETURN:
			case CPUI_NEW:
			case CPUI_INSERT:
				return false;
			default:
				break;
			}
			for (int4 i = 0; i < op->numInput(); ++i) {
				const Varnode *in = op->getIn(i);
				if (!in || !in->getSpace())
					continue;
				const spacetype st = in->getSpace()->getType();
				if (st == IPTR_CONSTANT || st == IPTR_INTERNAL || st == IPTR_IOP || st == IPTR_FSPEC)
					continue;
				if (in->isVolatile() || hasVolatileOrPersistBytes(in->getAddr(), in->getSize(), Varnode::volatil))
					return false;
			}

			const Varnode *out = op->getOut();
			if (!out)
				continue;
			const AddrSpace *spc = out->getSpace();
			const int4 sz = out->getSize();
			if (!spc || sz <= 0 || sz > 8)
				return false;

			if (spc->getType() == IPTR_INTERNAL) {
				writes_out.push_back(WrittenStorage{ out->getAddr(), sz, false });
				continue;
			}

			// Non-temporary writes in raw pre-SSA P-code must target register space only
			// (never RAM, code space, or stack space), and never volatile/persistent/SP storage.
			if (!reg_space || spc != reg_space || spc == data_space || spc == code_space || spc == stack_space)
				return false;
			if (out->isVolatile() || out->isPersist() ||
				hasVolatileOrPersistBytes(out->getAddr(), sz, Varnode::volatil | Varnode::persist) ||
				isStackPointerOverlap(out->getAddr(), sz))
				return false;

			if (sz == 1 && standalone_flag_offsets.count(out->getOffset())) {
				writes_out.push_back(WrittenStorage{ out->getAddr(), 1, true });
				continue;
			}
			if (matchesWritableStateStorage(out->getAddr(), sz)) {
				writes_out.push_back(WrittenStorage{ out->getAddr(), sz, false });
				continue;
			}
			return false;
		}
		return true;
	}

	/**
	 * \brief Prove on the raw pre-SSA CFG (using planned redirects) that no byte of \p ws
	 *        is live along any path reachable from any target in \p target_blocks.
	 */
	bool isWriteDeadFromTargets(
		const WrittenStorage &ws,
		const std::vector<const BlockBasic *> &target_blocks,
		const std::unordered_set<const BlockBasic *> &skipped_set,
		const std::unordered_map<const BlockBasic *, std::vector<std::pair<const BlockBasic *, const BlockBasic *>>> &redir_map) const
	{
		if (ws.size <= 0 || ws.size > 8 || ws.addr.isInvalid())
			return false;
		AddrSpace *spc = ws.addr.getSpace();
		const uintb base_off = ws.addr.getOffset();
		const uint8_t full_mask = (ws.size == 8) ? 0xFFu : static_cast<uint8_t>((1u << ws.size) - 1u);
		const FuncProto &proto = data.getFuncProto();

		auto overlapsMask = [&](const Address &a, int4 sz) -> uint8_t {
			if (a.isInvalid() || sz <= 0 || a.getSpace() != spc)
				return 0;
			const uintb a_off = a.getOffset();
			const uintb max_u = ~static_cast<uintb>(0);
			const uintb a_span = static_cast<uintb>(sz - 1);
			const uintb a_end = (a_off > max_u - a_span) ? max_u : (a_off + a_span);
			uint8_t m = 0;
			for (int4 k = 0; k < ws.size; ++k) {
				const uintb b_off = base_off + static_cast<uintb>(k);
				if (b_off >= a_off && b_off <= a_end)
					m |= static_cast<uint8_t>(1u << k);
			}
			return m;
		};

		auto isLiveAtReturn = [&](uint8_t mask) -> bool {
			if (spc != reg_space)
				return false;
			for (int4 k = 0; k < ws.size; ++k) {
				if ((mask & (1u << k)) == 0)
					continue;
				const Address byte_addr(spc, base_off + static_cast<uintb>(k));
				if (proto.characterizeAsOutput(byte_addr, 1) != ParamEntry::no_containment)
					return true;
				const uint4 eff = proto.hasEffect(byte_addr, 1);
				if (eff == EffectRecord::unaffected || eff == EffectRecord::return_address)
					return true;
			}
			return false;
		};

		std::unordered_map<const BlockBasic *, uint8_t> seen_live;
		std::vector<std::pair<const BlockBasic *, uint8_t>> work;
		work.reserve(target_blocks.size() * 2);
		for (const BlockBasic *t : target_blocks) {
			if (!t || skipped_set.count(t))
				return false;
			seen_live[t] = full_mask;
			work.emplace_back(t, full_mask);
		}

		for (size_t wi = 0; wi < work.size(); ++wi) {
			const BlockBasic *b = work[wi].first;
			uint8_t mask = work[wi].second;
			bool ended_by_return = false;

			for (auto oit = b->beginOp(); oit != b->endOp() && mask != 0; ++oit) {
				const PcodeOp *op = *oit;
				// Check explicit reads of overlapping storage first.
				for (int4 i = 0; i < op->numInput(); ++i) {
					const Varnode *in = op->getIn(i);
					if (in && (overlapsMask(in->getAddr(), in->getSize()) & mask) != 0)
						return false;
				}

				const OpCode opc = op->code();
				if (opc == CPUI_RETURN) {
					ended_by_return = true;
					if (isLiveAtReturn(mask))
						return false;
				} else if (opc == CPUI_CALL || opc == CPUI_CALLIND) {
					if (spc == reg_space) {
						FuncCallSpecs *fc = data.getCallSpecs(op);
						if (!fc) {
							if (!ws.is_flag)
								return false;
						} else {
							for (int4 k = 0; k < ws.size; ++k) {
								if ((mask & (1u << k)) == 0)
									continue;
								const Address byte_addr(spc, base_off + static_cast<uintb>(k));
								if (fc->characterizeAsInputParam(byte_addr, 1) != ParamEntry::no_containment)
									return false;
								if (fc->hasEffect(byte_addr, 1) == EffectRecord::killedbycall)
									mask &= static_cast<uint8_t>(~(1u << k));
							}
						}
					}
				} else if (opc == CPUI_CALLOTHER) {
					if (spc == reg_space && !ws.is_flag)
						return false;
				}

				// Kill bytes overwritten by this op's output.
				const Varnode *out = op->getOut();
				if (out) {
					mask &= static_cast<uint8_t>(~overlapsMask(out->getAddr(), out->getSize()));
				}
			}

			if (mask == 0)
				continue;

			if (b->sizeOut() == 0) {
				if (!ended_by_return && isLiveAtReturn(mask))
					return false;
				continue;
			}

			auto rit = redir_map.find(b);
			for (int4 s = 0; s < b->sizeOut(); ++s) {
				const BlockBasic *succ = static_cast<const BlockBasic *>(b->getOut(s));
				if (rit != redir_map.end()) {
					for (const auto &pr : rit->second) {
						if (pr.first == succ) {
							succ = pr.second;
							break;
						}
					}
				}
				if (!succ || skipped_set.count(succ))
					return false;
				uint8_t &prev = seen_live[succ];
				const uint8_t newly_live = static_cast<uint8_t>(mask & ~prev);
				if (newly_live != 0) {
					prev |= newly_live;
					work.emplace_back(succ, newly_live);
				}
			}
		}

		return true;
	}
};

} // namespace

DeflattenPlan analyzeDeflattenPlan(Funcdata &data)
{
	DeflattenPlan best;
	const BlockGraph &graph = data.getBasicBlocks();
	if (graph.getSize() < 4)
		return best;

	for (int4 bi = 0; bi < graph.getSize(); ++bi) {
		const BlockBasic *header = static_cast<const BlockBasic *>(graph.getBlock(bi));
		if (!header || header->isEntryPoint() || header->getStart().isInvalid())
			continue;
		const int4 nin = header->sizeIn();
		if (nin < 2 || nin > kMaxDispatcherInEdges)
			continue;
		if (!isPureDispatchCandidate(header, header))
			continue;

		// Require at least one loop back-edge into header.
		bool has_backedge = false;
		for (int4 i = 0; i < nin; ++i) {
			if (dominates(header, header->getIn(i), graph.getSize())) {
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
	if (plan.empty() || plan.skipped_blocks.empty() || plan.state_storages.empty())
		return false;

	const BlockGraph &graph = data.getBasicBlocks();
	if (graph.getSize() < 4)
		return false;
	const BlockBasic *entry_block = static_cast<const BlockBasic *>(graph.getBlock(0));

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

	// Strictly resolve a non-entry block uniquely, disambiguating duplicate getStart()
	// (such as Ghidra's synthetic newfront entry block or SLEIGH intra-instruction splits).
	auto findNonEntryBlock = [&](const Address &start, const Address &stop) -> BlockBasic * {
		if (start.isInvalid())
			return nullptr;
		auto it = blocks_by_start.find(start.getOffset());
		if (it == blocks_by_start.end())
			return nullptr;
		BlockBasic *exact = nullptr;
		int exact_matches = 0;
		BlockBasic *start_only = nullptr;
		int start_matches = 0;
		for (BlockBasic *bb : it->second) {
			if (bb->isEntryPoint() || bb == entry_block || bb->getStart() != start)
				continue;
			start_only = bb;
			start_matches++;
			if (!stop.isInvalid() && bb->getStop() == stop) {
				exact = bb;
				exact_matches++;
			}
		}
		if (exact_matches == 1)
			return exact;
		if (exact_matches > 1)
			return nullptr;
		return (start_matches == 1) ? start_only : nullptr;
	};

	BlockBasic *header = findNonEntryBlock(plan.header_start, plan.header_stop);
	if (!header)
		return false;

	PreSsaChecker checker(data, plan.state_storages);
	std::unordered_set<const BlockBasic *> skipped_set;
	std::vector<WrittenStorage> skipped_writes;
	skipped_set.reserve(plan.skipped_blocks.size() * 2);

	// Verify raw pre-SSA purity of every recorded skipped block before resolving redirects.
	for (const DeflattenBlockKey &sk : plan.skipped_blocks) {
		BlockBasic *sb = findNonEntryBlock(sk.start, sk.stop);
		if (!sb)
			return false;
		if (skipped_set.insert(sb).second) {
			if (!checker.checkBlockPure(sb, skipped_writes))
				return false;
		}
	}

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

	auto reachesThroughPureJumps = [&](BlockBasic *from, const BlockBasic *target,
		std::vector<const BlockBasic *> &bridges_out,
		std::vector<WrittenStorage> &bridge_writes_out) -> bool {
		bridges_out.clear();
		bridge_writes_out.clear();
		const BlockBasic *cur = from;
		std::unordered_set<const BlockBasic *> seen;
		for (int hops = 0; hops < 6 && cur; ++hops) {
			if (cur == target)
				return true;
			if (!seen.insert(cur).second)
				return false;
			if (cur->isEntryPoint() || cur == entry_block || cur->sizeOut() != 1)
				return false;
			if (!cur->getStart().isInvalid() && plan_endpoints.count(cur->getStart().getOffset()))
				return false;
			if (!checker.checkBlockPure(cur, bridge_writes_out))
				return false;
			bridges_out.push_back(cur);
			cur = static_cast<const BlockBasic *>(cur->getOut(0));
		}
		return false;
	};

	auto findOutSlotReaching = [&](BlockBasic *bb, const BlockBasic *target,
		BlockBasic *&direct_dst_out,
		std::vector<const BlockBasic *> &bridges_out,
		std::vector<WrittenStorage> &bridge_writes_out) -> int4 {
		int4 found_slot = -1;
		int count = 0;
		std::vector<const BlockBasic *> tmp_bridges;
		std::vector<WrittenStorage> tmp_writes;
		for (int4 s = 0; s < bb->sizeOut(); ++s) {
			BlockBasic *out_bb = static_cast<BlockBasic *>(bb->getOut(s));
			if (reachesThroughPureJumps(out_bb, target, tmp_bridges, tmp_writes)) {
				found_slot = s;
				direct_dst_out = out_bb;
				bridges_out = tmp_bridges;
				bridge_writes_out = tmp_writes;
				count++;
			}
		}
		return (count == 1) ? found_slot : -1;
	};

	// Phase 1: fail-closed validation — every redirect must match uniquely and every
	// skipped/bridge block must pass raw pre-SSA purity and deadness checks before mutating CFG.
	for (const auto &r : plan.redirects) {
		BlockBasic *old_dst = r.old_dst_start.isInvalid()
			? header
			: findNonEntryBlock(r.old_dst_start, r.old_dst_stop);
		BlockBasic *new_dst = findNonEntryBlock(r.new_dst_start, r.new_dst_stop);
		if (!old_dst || !new_dst || new_dst == header || new_dst == old_dst)
			return false;

		BlockBasic *exact_src = nullptr;
		int exact_count = 0;
		BlockBasic *fallback_src = nullptr;
		int fallback_count = 0;

		if (!r.src_start.isInvalid()) {
			auto it = blocks_by_start.find(r.src_start.getOffset());
			if (it != blocks_by_start.end()) {
				for (BlockBasic *bb : it->second) {
					if (bb->getStart() != r.src_start || bb->isEntryPoint() != r.src_is_entry)
						continue;
					BlockBasic *tmp_direct = nullptr;
					std::vector<const BlockBasic *> tmp_bridges;
					std::vector<WrittenStorage> tmp_writes;
					if (findOutSlotReaching(bb, old_dst, tmp_direct, tmp_bridges, tmp_writes) < 0)
						continue;
					if (bb->getStop() == r.src_stop) {
						exact_src = bb;
						exact_count++;
					} else if (!bb->getStop().isInvalid() && !r.src_stop.isInvalid() &&
						bb->getStop() < r.src_stop && tmp_direct != old_dst) {
						// Pass 1 may have spliced a verified pure bridge block onto bb;
						// only permit fallback when bypassed bridge block(s) passed purity check.
						fallback_src = bb;
						fallback_count++;
					}
				}
			}
		} else {
			for (BlockBasic *bb : invalid_start_blocks) {
				if (bb->isEntryPoint() != r.src_is_entry)
					continue;
				BlockBasic *tmp_direct = nullptr;
				std::vector<const BlockBasic *> tmp_bridges;
				std::vector<WrittenStorage> tmp_writes;
				if (findOutSlotReaching(bb, old_dst, tmp_direct, tmp_bridges, tmp_writes) < 0)
					continue;
				// Intra-instruction sub-block (e.g. cmov true arm): match by normalized parent + slot or op addr.
				if (!r.src_parent_start.isInvalid() && r.src_parent_out_slot >= 0 && bb->sizeIn() == 1) {
					const BlockBasic *p = static_cast<const BlockBasic *>(bb->getIn(0));
					if (p && p->getStart() == r.src_parent_start) {
						int4 p_slot = p->getOutIndex(bb);
						if (p->sizeOut() == 2 && p->lastOp() && p->lastOp()->isFallthruTrue()) {
							p_slot = 1 - p_slot;
						}
						if (p_slot == r.src_parent_out_slot) {
							exact_src = bb;
							exact_count++;
						}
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

		if (exact_count > 1)
			return false;
		BlockBasic *src = (exact_count == 1)
			? exact_src
			: ((exact_count == 0 && fallback_count == 1) ? fallback_src : nullptr);
		if (!src || src == header || src == old_dst || skipped_set.count(src))
			return false;

		BlockBasic *direct_old_dst = nullptr;
		std::vector<const BlockBasic *> chosen_bridges;
		std::vector<WrittenStorage> chosen_bridge_writes;
		int4 slot = findOutSlotReaching(src, old_dst, direct_old_dst, chosen_bridges, chosen_bridge_writes);
		if (slot < 0 || !direct_old_dst || direct_old_dst->isEntryPoint() ||
			direct_old_dst == entry_block || new_dst == direct_old_dst)
			return false;
		if (src->sizeOut() != 1 && src->sizeOut() != 2)
			return false;
		if (src->sizeOut() == 2) {
			PcodeOp *last = src->lastOp();
			if (!last || last->code() != CPUI_CBRANCH || last->isFallthruTrue())
				return false;
		}
		for (const BlockBasic *br : chosen_bridges) {
			if (skipped_set.insert(br).second) {
				if (!checker.checkBlockPure(br, skipped_writes))
					return false;
			}
		}
		resolved.push_back(ResolvedRedirect{ src, direct_old_dst, new_dst, slot });
	}

	// Verify no redirect source or target was absorbed into skipped_set (e.g. as a bridge)
	// and verify every skipped/bridge block write is provably dead at all target blocks.
	std::unordered_map<const BlockBasic *, std::vector<std::pair<const BlockBasic *, const BlockBasic *>>> redir_map;
	std::unordered_set<const BlockBasic *> target_set;
	std::vector<const BlockBasic *> target_blocks;
	for (const auto &rr : resolved) {
		if (skipped_set.count(rr.src) || skipped_set.count(rr.new_dst))
			return false;
		redir_map[rr.src].emplace_back(rr.old_dst, rr.new_dst);
		if (target_set.insert(rr.new_dst).second)
			target_blocks.push_back(rr.new_dst);
	}

	std::unordered_set<WrittenStorage, WrittenStorageHash> unique_writes(skipped_writes.begin(), skipped_writes.end());
	for (const WrittenStorage &ws : unique_writes) {
		if (!checker.isWriteDeadFromTargets(ws, target_blocks, skipped_set, redir_map))
			return false;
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

} // namespace rz_ghidra_deobf
