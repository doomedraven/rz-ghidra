// SPDX-FileCopyrightText: 2024 Crabtux <crabtux@mail.ustc.edu.cn>
// SPDX-License-Identifier: LGPL-3.0-or-later

#include "RizinLoadImage.h"
#include "RizinUtils.h"
#include "PcodeFixupPreprocessor.h"

#include <funcdata.hh>
#include <flow.hh>
#include <jumptable.hh>
#include <override.hh>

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
	if (bobj && bobj->sections && !rz_pvector_empty(bobj->sections))
	{
		if (addr == 0)
			return false;
		RzBinSection *sec = rz_bin_get_section_at(bobj, addr, true);
		if (!sec || !(sec->perm & RZ_PERM_X))
			return false;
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
		if (!bb || !bb->ninstr)
			continue;

		bool interior_ok = true;
		for (size_t i = 0; i + 1 < bb->ninstr; ++i)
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
		if (hint->jump != UT64_MAX && isExecutableTarget(core, hint->jump))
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
