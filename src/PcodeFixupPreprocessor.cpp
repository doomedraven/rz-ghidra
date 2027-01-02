// SPDX-FileCopyrightText: 2024 Crabtux <crabtux@mail.ustc.edu.cn>
// SPDX-License-Identifier: LGPL-3.0-or-later

#include "RizinLoadImage.h"
#include "RizinUtils.h"
#include "PcodeFixupPreprocessor.h"

#include <funcdata.hh>
#include <flow.hh>
#include <jumptable.hh>
#include <override.hh>
#include <translate.hh>

#include <queue>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace ghidra;

namespace {

static bool isIndirectJumpOp(ut64 op_type)
{
	ut32 base_type = static_cast<ut32>(op_type & RZ_ANALYSIS_OP_TYPE_MASK);
	if (base_type == RZ_ANALYSIS_OP_TYPE_UJMP)
		return true;
	if (base_type == RZ_ANALYSIS_OP_TYPE_JMP &&
		(op_type & (RZ_ANALYSIS_OP_TYPE_MEM | RZ_ANALYSIS_OP_TYPE_REG | RZ_ANALYSIS_OP_TYPE_IND)) != 0)
		return true;
	return false;
}

static bool isDirectFlowStopper(ut64 op_type)
{
	ut32 base_type = static_cast<ut32>(op_type & RZ_ANALYSIS_OP_TYPE_MASK);
	switch (base_type)
	{
	case RZ_ANALYSIS_OP_TYPE_CALL:
	case RZ_ANALYSIS_OP_TYPE_UCALL:
	case RZ_ANALYSIS_OP_TYPE_CCALL:
	case RZ_ANALYSIS_OP_TYPE_UCCALL:
	case RZ_ANALYSIS_OP_TYPE_RET:
	case RZ_ANALYSIS_OP_TYPE_CRET:
	case RZ_ANALYSIS_OP_TYPE_SWI:
	case RZ_ANALYSIS_OP_TYPE_CSWI:
	case RZ_ANALYSIS_OP_TYPE_TRAP:
	case RZ_ANALYSIS_OP_TYPE_ILL:
	case RZ_ANALYSIS_OP_TYPE_UNK:
	case RZ_ANALYSIS_OP_TYPE_UJMP:
	case RZ_ANALYSIS_OP_TYPE_UCJMP:
	case RZ_ANALYSIS_OP_TYPE_JMP:
	case RZ_ANALYSIS_OP_TYPE_CJMP:
	case RZ_ANALYSIS_OP_TYPE_SWITCH:
		return true;
	default:
		return false;
	}
}

static bool isExecutableTarget(RzCore *core, ut64 addr)
{
	if (!core || !core->io || addr == UT64_MAX)
		return false;
	RzBinObject *bobj = core->bin ? rz_bin_cur_object(core->bin) : nullptr;
	if (core->io->va && bobj && bobj->sections && !rz_pvector_empty(bobj->sections))
	{
		bool has_sections = false;
		bool has_segments = false;
		void **sec_it;
		rz_pvector_foreach(bobj->sections, sec_it) {
			RzBinSection *s = static_cast<RzBinSection *>(*sec_it);
			if (!s)
				continue;
			if (s->is_segment)
				has_segments = true;
			else
				has_sections = true;
			if (has_sections)
				break;
		}
		if (has_sections)
		{
			if (addr == 0)
				return false;
			RzBinSection *sec = rz_bin_get_section_at(bobj, addr, true);
			if (!sec || !(sec->perm & RZ_PERM_X))
				return false;
		}
		else if (has_segments)
		{
			if (addr == 0)
				return false;
			RzBinSection *seg = rz_bin_get_segment_at(bobj, addr, true);
			if (!seg || !(seg->perm & RZ_PERM_X))
				return false;
		}
		else
		{
			RzIOMap *map = rz_io_map_get(core->io, addr);
			if (!map || !(map->perm & RZ_PERM_X))
				return false;
		}
	}
	else
	{
		RzIOMap *map = core->io->va ? rz_io_map_get(core->io, addr) : rz_io_map_get_paddr(core->io, addr);
		if (!map || !(map->perm & RZ_PERM_X))
			return false;
	}
	ut8 probe = 0;
	return rz_io_nread_at(core->io, addr, &probe, 1) == 1;
}

static bool isIndirectJumpAt(RzCore *core, ut64 addr)
{
	if (!core || !core->analysis || !core->io || addr == UT64_MAX)
		return false;
	ut8 buf[32] = { 0 };
	int nread = rz_io_nread_at(core->io, addr, buf, sizeof(buf));
	if (nread <= 0)
		return false;
	RzAnalysisOp op;
	rz_analysis_op_init(&op);
	int sz = rz_analysis_op(core->analysis, &op, addr, buf, nread, RZ_ANALYSIS_OP_MASK_BASIC);
	bool ok = sz > 0 && isIndirectJumpOp(op.type);
	rz_analysis_op_fini(&op);
	return ok;
}

static bool hasRizinJumpHint(RzCore *core, ut64 addr)
{
	if (!core || !core->analysis || addr == UT64_MAX)
		return false;
	RzAnalysisHint *hint = rz_analysis_hint_get(core->analysis, addr);
	bool has = hint && hint->jump != UT64_MAX;
	rz_analysis_hint_free(hint);
	return has;
}

class BranchIndDetector : public PcodeEmit
{
	public:
		bool found = false;
		void dump(const Address &, OpCode opc, VarnodeData *, VarnodeData *, int4) override
		{
			if (opc == CPUI_BRANCHIND)
				found = true;
		}
};

static bool sleighEmitsBranchInd(RizinArchitecture &arch, ut64 va)
{
	if (!arch.translate || va == UT64_MAX)
		return false;
	BranchIndDetector det;
	try
	{
		arch.translate->oneInstruction(det, Address(arch.getDefaultCodeSpace(), va));
	}
	catch (const LowlevelError &)
	{
		return false;
	}
	return det.found;
}

template <typename Fn>
static void forEachSwitchCase(RzList *cases, Fn &&fn)
{
	if (!cases)
		return;
	RzListIter *iter;
	void *pos;
	rz_list_foreach(cases, iter, pos) {
		if (!fn(static_cast<RzAnalysisCaseOp *>(pos)))
			break;
	}
}

template <typename Fn>
static void forEachSwitchCase(RzPVector *cases, Fn &&fn)
{
	if (!cases)
		return;
	void **iter;
	rz_pvector_foreach(cases, iter) {
		if (!fn(static_cast<RzAnalysisCaseOp *>(*iter)))
			break;
	}
}

static ut64 findBlockIndirectJumpAddr(RzAnalysisBlock *bb, RzCore *core)
{
	if (!bb || bb->ninstr <= 0 || !core || !core->analysis || !core->io)
		return UT64_MAX;
	const int last_idx = bb->ninstr - 1;
	ut64 last_addr = rz_analysis_block_get_op_addr(bb, last_idx);
	if (last_addr != UT64_MAX && isIndirectJumpAt(core, last_addr))
		return last_addr;
	RzAnalysisOptions *opts = rz_analysis_get_options(core->analysis);
	if (opts && opts->delay && bb->ninstr >= 2)
	{
		// On delay-slot architectures (e.g., MIPS, SPARC, SH), the indirect branch
		// precedes one or more trailing delay-slot instructions in the same block.
		const int min_idx = last_idx >= 4 ? last_idx - 4 : 0;
		for (int idx = last_idx - 1; idx >= min_idx; --idx)
		{
			ut64 ia = rz_analysis_block_get_op_addr(bb, idx);
			if (ia == UT64_MAX)
				continue;
			ut8 buf[32] = { 0 };
			int nread = rz_io_nread_at(core->io, ia, buf, sizeof(buf));
			if (nread <= 0)
				continue;
			RzAnalysisOp op;
			rz_analysis_op_init(&op);
			int sz = rz_analysis_op(core->analysis, &op, ia, buf, nread, RZ_ANALYSIS_OP_MASK_BASIC);
			bool match = sz > 0 && op.delay > 0 && op.delay >= (last_idx - idx) &&
				isIndirectJumpOp(op.type);
			rz_analysis_op_fini(&op);
			if (match)
				return ia;
		}
	}
	return UT64_MAX;
}

static bool extractJumpTableHintFromBlock(RzAnalysisBlock *bb, RzCore *core, RizinArchitecture &arch,
	ut64 &sw_va_out, std::vector<Address> &targets_out)
{
	if (!bb || bb->ninstr <= 0 || !core || !core->analysis || !core->io)
		return false;
	AddrSpace *code_spc = arch.getDefaultCodeSpace();
	targets_out.clear();
	std::unordered_set<ut64> seen_targets;
	ut64 sw_va = UT64_MAX;

	if (bb->switch_op && bb->switch_op->cases)
	{
		sw_va = bb->switch_op->addr != UT64_MAX ? bb->switch_op->addr : findBlockIndirectJumpAddr(bb, core);
		if (sw_va == UT64_MAX || !isIndirectJumpAt(core, sw_va))
			return false;
		bool corrupt = false;
		forEachSwitchCase(bb->switch_op->cases, [&](RzAnalysisCaseOp *cop) -> bool {
			if (!cop || !isExecutableTarget(core, cop->jump))
			{
				corrupt = true;
				return false;
			}
			if (seen_targets.insert(cop->jump).second)
				targets_out.emplace_back(code_spc, cop->jump);
			return true;
		});
		if (corrupt)
		{
			targets_out.clear();
			return false;
		}
		if (bb->fail != UT64_MAX)
		{
			if (!isExecutableTarget(core, bb->fail))
			{
				targets_out.clear();
				return false;
			}
			if (seen_targets.insert(bb->fail).second)
				targets_out.emplace_back(code_spc, bb->fail);
		}
		else if (bb->switch_op->def_val != UT64_MAX && bb->switch_op->def_val != 0)
		{
			if (isExecutableTarget(core, bb->switch_op->def_val) &&
				seen_targets.insert(bb->switch_op->def_val).second)
			{
				targets_out.emplace_back(code_spc, bb->switch_op->def_val);
			}
		}
	}
	else if (bb->jump != UT64_MAX && bb->fail != UT64_MAX && bb->jump != bb->fail)
	{
		// Intra-block indirect-register branches (e.g., cmov-selected targets) may be stored
		// directly in bb->jump/bb->fail without creating a switch_op.
		sw_va = findBlockIndirectJumpAddr(bb, core);
		if (sw_va != UT64_MAX &&
			isExecutableTarget(core, bb->jump) && isExecutableTarget(core, bb->fail))
		{
			targets_out.emplace_back(code_spc, bb->jump);
			targets_out.emplace_back(code_spc, bb->fail);
		}
	}

	if (targets_out.size() < 2 || targets_out.size() > 512)
	{
		targets_out.clear();
		return false;
	}
	sw_va_out = sw_va;
	return true;
}

static bool isPossibleTruncatedIndirectJump(Funcdata *func, PcodeOp *op)
{
	if (!func || !op)
		return false;
	if (FuncCallSpecs *fc = func->getCallSpecs(op))
	{
		if (fc->isBadJumpTable())
			return true;
	}
	BlockBasic *bb = op->getParent();
	if (!bb)
		return false;
	// FlowInfo::truncateIndirectJump inserts an artificialHalt (CPUI_RETURN at op->getAddr())
	// immediately after the converted CALLIND/CALL in the same basic block.
	auto it = op->getBasicIter();
	for (++it; it != bb->endOp(); ++it)
	{
		PcodeOp *next = *it;
		if (next->getAddr() != op->getAddr())
			break;
		if (next->code() == CPUI_RETURN)
			return true;
	}
	return false;
}

} // namespace

void PcodeFixupPreprocessor::fixupSharedReturnJumpToRelocs(RzAnalysisFunction *function, Funcdata *func, RzCore *core, RizinArchitecture &arch)
{
	RzList *xrefs = rz_analysis_function_get_xrefs_from(function);
	rz_list_foreach_cpp<RzAnalysisXRef>(xrefs, [&](RzAnalysisXRef *xref){
		// To ensure the instruction is a `jmp` instruction
		if (xref->type == RZ_ANALYSIS_XREF_TYPE_CODE)
		{
			// If the target location is a imported function, then do the patch.
			RzBinReloc *reloc = rz_core_get_reloc_to(core, xref->to);
			if (reloc != nullptr && reloc->import != nullptr)
				func->getOverride().insertFlowOverride(Address(arch.getDefaultCodeSpace(), xref->from), Override::CALL_RETURN);
		}
	});
}

void PcodeFixupPreprocessor::applyRizinCfgHints(RzAnalysisFunction *function, Funcdata *func, RzCore *core, RizinArchitecture &arch)
{
	if (!function || !function->bbs || !func || !core || !core->analysis || !core->io)
		return;
	AddrSpace *code_spc = arch.getDefaultCodeSpace();
	std::unordered_map<ut64, RzAnalysisBlock *> bb_by_addr;
	void **it;
	rz_pvector_foreach(function->bbs, it) {
		RzAnalysisBlock *bb = static_cast<RzAnalysisBlock *>(*it);
		if (bb)
			bb_by_addr.emplace(bb->addr, bb);
	}

	// Only install JumpTable overrides on indirect jumps verified directly reachable
	// from function->addr via call-free direct control flow; Ghidra's JumpTable::switchOver
	// dereferences indirect->getParent() unconditionally and crashes on unreached overrides.
	std::queue<ut64> worklist;
	std::unordered_set<ut64> visited;
	std::vector<ut64> reached_ijmps;
	worklist.push(function->addr);
	visited.insert(function->addr);

	while (!worklist.empty() && visited.size() <= 256)
	{
		ut64 cur_addr = worklist.front();
		worklist.pop();
		auto found = bb_by_addr.find(cur_addr);
		if (found == bb_by_addr.end())
			continue;
		RzAnalysisBlock *bb = found->second;
		if (!bb || bb->ninstr <= 0)
			continue;

		bool interior_ok = true;
		for (int i = 0; i + 1 < bb->ninstr; ++i)
		{
			ut64 ia = rz_analysis_block_get_op_addr(bb, i);
			if (ia == UT64_MAX)
			{
				interior_ok = false;
				break;
			}
			ut8 buf[32] = { 0 };
			int nread = rz_io_nread_at(core->io, ia, buf, sizeof(buf));
			if (nread <= 0)
			{
				interior_ok = false;
				break;
			}
			RzAnalysisOp op;
			rz_analysis_op_init(&op);
			int sz = rz_analysis_op(core->analysis, &op, ia, buf, nread, RZ_ANALYSIS_OP_MASK_BASIC);
			bool stops = (sz <= 0) || isDirectFlowStopper(op.type);
			rz_analysis_op_fini(&op);
			if (stops)
			{
				interior_ok = false;
				break;
			}
		}
		if (!interior_ok)
			continue;

		ut64 term_addr = rz_analysis_block_get_op_addr(bb, bb->ninstr - 1);
		if (term_addr == UT64_MAX)
			continue;
		ut8 buf[32] = { 0 };
		int nread = rz_io_nread_at(core->io, term_addr, buf, sizeof(buf));
		if (nread <= 0)
			continue;
		RzAnalysisOp op;
		rz_analysis_op_init(&op);
		int sz = rz_analysis_op(core->analysis, &op, term_addr, buf, nread, RZ_ANALYSIS_OP_MASK_BASIC);
		ut64 full_type = op.type;
		rz_analysis_op_fini(&op);
		if (sz <= 0)
			continue;

		Address term_ghidra(code_spc, term_addr);
		if (func->getOverride().getFlowOverride(term_ghidra) != Override::NONE)
			continue;

		if (isIndirectJumpOp(full_type))
		{
			reached_ijmps.push_back(term_addr);
			continue;
		}

		ut32 base_type = static_cast<ut32>(full_type & RZ_ANALYSIS_OP_TYPE_MASK);
		if (base_type == RZ_ANALYSIS_OP_TYPE_JMP)
		{
			if (bb->jump != UT64_MAX && rz_core_get_reloc_to(core, bb->jump) == nullptr &&
				visited.insert(bb->jump).second)
				worklist.push(bb->jump);
		}
		else if (base_type == RZ_ANALYSIS_OP_TYPE_CJMP)
		{
			if (bb->jump != UT64_MAX && visited.insert(bb->jump).second)
				worklist.push(bb->jump);
			if (bb->fail != UT64_MAX && visited.insert(bb->fail).second)
				worklist.push(bb->fail);
		}
		else if (!isDirectFlowStopper(full_type))
		{
			if (bb->jump != UT64_MAX && visited.insert(bb->jump).second)
				worklist.push(bb->jump);
		}
	}

	for (ut64 term_addr : reached_ijmps)
	{
		RzAnalysisHint *hint = rz_analysis_hint_get(core->analysis, term_addr);
		if (!hint)
			continue;
		if (hint->jump != UT64_MAX && isExecutableTarget(core, hint->jump) &&
			sleighEmitsBranchInd(arch, term_addr))
		{
			Address from_addr(code_spc, term_addr);
			bool has_jt = false;
			for (int4 i = 0; i < func->numJumpTables(); ++i)
			{
				JumpTable *existing = func->getJumpTable(i);
				if (existing && existing->getOpAddress() == from_addr)
				{
					has_jt = true;
					break;
				}
			}
			if (!has_jt)
			{
				Address to_addr(code_spc, hint->jump);
				JumpTable *jt = func->installJumpTable(from_addr);
				if (jt)
					jt->setOverride({ to_addr }, Address(), 0, 0);
			}
		}
		rz_analysis_hint_free(hint);
	}
}

void PcodeFixupPreprocessor::collectRizinJumpTableHints(RzAnalysisFunction *function, Funcdata *func,
	RzCore *core, RizinArchitecture &arch, RizinJumpTableHints &out)
{
	if (!function || !function->bbs || !func || !core || !core->analysis || !core->io)
		return;
	AddrSpace *code_spc = arch.getDefaultCodeSpace();
	void **it;
	rz_pvector_foreach(function->bbs, it) {
		RzAnalysisBlock *bb = static_cast<RzAnalysisBlock *>(*it);
		ut64 sw_va = UT64_MAX;
		std::vector<Address> addrtable;
		if (!extractJumpTableHintFromBlock(bb, core, arch, sw_va, addrtable))
			continue;
		if (out.find(sw_va) != out.end())
			continue;
		if (hasRizinJumpHint(core, sw_va))
			continue;
		if (func->getOverride().getFlowOverride(Address(code_spc, sw_va)) != Override::NONE)
			continue;
		if (!sleighEmitsBranchInd(arch, sw_va))
			continue;
		out.emplace(sw_va, std::move(addrtable));
	}
}

ut64 PcodeFixupPreprocessor::findEntryBlockJumpTable(RzAnalysisFunction *function, Funcdata *func,
	RzCore *core, RizinArchitecture &arch, const RizinJumpTableHints &hints)
{
	if (!function || !function->bbs || !func || !core || !core->analysis || !core->io || hints.empty())
		return UT64_MAX;
	RzAnalysisBlock *entry_bb = nullptr;
	void **it;
	rz_pvector_foreach(function->bbs, it) {
		RzAnalysisBlock *bb = static_cast<RzAnalysisBlock *>(*it);
		if (bb && bb->addr == function->addr)
		{
			entry_bb = bb;
			break;
		}
	}
	if (!entry_bb || entry_bb->ninstr <= 0)
		return UT64_MAX;

	ut64 sw_va = UT64_MAX;
	if (entry_bb->switch_op && entry_bb->switch_op->cases && entry_bb->switch_op->addr != UT64_MAX)
		sw_va = entry_bb->switch_op->addr;
	else
		sw_va = findBlockIndirectJumpAddr(entry_bb, core);
	if (sw_va == UT64_MAX || hints.find(sw_va) == hints.end())
		return UT64_MAX;

	// Verify strictly the single entry block has no interior control-flow stopper before sw_va.
	bool reached_sw = false;
	for (int i = 0; i < entry_bb->ninstr; ++i)
	{
		ut64 ia = rz_analysis_block_get_op_addr(entry_bb, i);
		if (ia == UT64_MAX)
			return UT64_MAX;
		if (ia == sw_va)
		{
			reached_sw = true;
			break;
		}
		ut8 buf[32] = { 0 };
		int nread = rz_io_nread_at(core->io, ia, buf, sizeof(buf));
		if (nread <= 0)
			return UT64_MAX;
		RzAnalysisOp op;
		rz_analysis_op_init(&op);
		int sz = rz_analysis_op(core->analysis, &op, ia, buf, nread, RZ_ANALYSIS_OP_MASK_BASIC);
		bool stops = (sz <= 0) || isDirectFlowStopper(op.type);
		rz_analysis_op_fini(&op);
		if (stops)
			return UT64_MAX;
	}
	if (!reached_sw)
		return UT64_MAX;

	Address sw_addr(arch.getDefaultCodeSpace(), sw_va);
	if (func->getOverride().getFlowOverride(sw_addr) != Override::NONE || hasRizinJumpHint(core, sw_va))
		return UT64_MAX;
	for (int4 i = 0; i < func->numJumpTables(); ++i)
	{
		JumpTable *existing = func->getJumpTable(i);
		if (existing && existing->getOpAddress() == sw_addr)
			return UT64_MAX;
	}
	if (!sleighEmitsBranchInd(arch, sw_va))
		return UT64_MAX;
	return sw_va;
}

void PcodeFixupPreprocessor::findReachedRizinJumpTables(Funcdata *func, RizinArchitecture &arch,
	RizinJumpTableHints &hints,
	const std::unordered_set<ut64> &installed, const std::unordered_set<ut64> &poisoned,
	std::unordered_set<ut64> &checked_non_jt_vas,
	std::vector<ut64> &pending)
{
	if (!func)
		return;
	std::unordered_set<ut64> seen(pending.begin(), pending.end());
	std::vector<ut64> candidates;

	// Phase 1 (pure Ghidra state, no Rizin API calls): inspect strictly reached alive ops.
	// Never match CPUI_RETURN: FlowInfo::truncateIndirectJump only produces CPUI_RETURN for
	// JumpTable::fail_return (testForReturnAddress), which still fails even with an override
	// and leaves jt->indirect == nullptr, crashing JumpTable::switchOver.
	for (auto iter = func->beginOpAlive(); iter != func->endOpAlive(); ++iter)
	{
		PcodeOp *op = *iter;
		if (!op || op->isDead())
			continue;
		OpCode opc = op->code();
		if (opc != CPUI_BRANCHIND && opc != CPUI_CALLIND && opc != CPUI_CALL)
			continue;
		ut64 va = op->getAddr().getOffset();
		if (installed.count(va) || poisoned.count(va) || checked_non_jt_vas.count(va))
			continue;
		if (func->getOverride().getFlowOverride(op->getAddr()) != Override::NONE)
		{
			checked_non_jt_vas.insert(va);
			continue;
		}
		if (opc == CPUI_BRANCHIND)
		{
			JumpTable *existing = func->findJumpTable(op);
			if (existing && (existing->isOverride() || !existing->isPartial()))
				continue;
		}
		else
		{
			// Skip ordinary CALL/CALLIND ops that were not produced by FlowInfo::truncateIndirectJump.
			if (opc == CPUI_CALL && hints.find(va) == hints.end())
				continue;
			if (!isPossibleTruncatedIndirectJump(func, op))
				continue;
		}
		if (seen.insert(va).second)
			candidates.push_back(va);
	}

	if (candidates.empty())
		return;

	// Phase 2: wake RzCore under RzCoreLock for lazy Rizin analysis/IO verification.
	RzCoreLock core_lock(arch.getCore());
	RzCore *core = core_lock;
	if (!core || !core->analysis || !core->io)
		return;

	for (ut64 va : candidates)
	{
		if (hasRizinJumpHint(core, va))
		{
			checked_non_jt_vas.insert(va);
			continue;
		}
		if (hints.find(va) == hints.end())
		{
			// Lazily inspect analysis blocks at this reached indirect-branch site so
			// tail-merged / shared blocks outside function->bbs also receive hints.
			RzList *blks = rz_analysis_get_blocks_in(core->analysis, va);
			if (blks)
			{
				void *it_b;
				RzListIter *liter;
				rz_list_foreach(blks, liter, it_b) {
					RzAnalysisBlock *bb = static_cast<RzAnalysisBlock *>(it_b);
					ut64 sw_va = UT64_MAX;
					std::vector<Address> targets;
					if (extractJumpTableHintFromBlock(bb, core, arch, sw_va, targets) && sw_va == va)
					{
						hints.emplace(sw_va, std::move(targets));
						break;
					}
				}
				rz_list_free(blks);
			}
		}
		if (hints.find(va) == hints.end() || !isIndirectJumpAt(core, va) || !sleighEmitsBranchInd(arch, va))
		{
			checked_non_jt_vas.insert(va);
			continue;
		}
		pending.push_back(va);
	}
}

void PcodeFixupPreprocessor::installRizinJumpTableOverride(Funcdata *func, RizinArchitecture &arch, ut64 sw_va,
	const std::vector<Address> &targets)
{
	if (!func || targets.size() < 2)
		return;
	Address sw_addr(arch.getDefaultCodeSpace(), sw_va);
	for (int4 i = 0; i < func->numJumpTables(); ++i)
	{
		JumpTable *existing = func->getJumpTable(i);
		if (existing && existing->getOpAddress() == sw_addr)
		{
			existing->setOverride(targets, Address(), 0, 0);
			return;
		}
	}
	JumpTable *jt = func->installJumpTable(sw_addr);
	if (jt)
		jt->setOverride(targets, Address(), 0, 0);
}

void PcodeFixupPreprocessor::removeRizinJumpTableOverride(Funcdata *func, RizinArchitecture &arch, ut64 sw_va)
{
	if (!func)
		return;
	Address sw_addr(arch.getDefaultCodeSpace(), sw_va);
	for (int4 i = 0; i < func->numJumpTables(); ++i)
	{
		JumpTable *jt = func->getJumpTable(i);
		if (jt && jt->getOpAddress() == sw_addr)
		{
			func->removeJumpTable(jt);
			return;
		}
	}
}

void PcodeFixupPreprocessor::pruneUnreachedJumpTableOverrides(Funcdata *func,
	std::unordered_set<ut64> &installed, std::unordered_set<ut64> &poisoned)
{
	if (!func)
		return;
	std::vector<JumpTable *> unreached;
	for (int4 i = 0; i < func->numJumpTables(); ++i)
	{
		JumpTable *jt = func->getJumpTable(i);
		if (!jt || !jt->isOverride())
			continue;
		PcodeOp *ind = jt->getIndirectOp();
		if (!ind || ind->isDead())
			unreached.push_back(jt);
	}
	for (JumpTable *jt : unreached)
	{
		ut64 va = jt->getOpAddress().getOffset();
		installed.erase(va);
		poisoned.insert(va);
		func->removeJumpTable(jt);
	}
}
