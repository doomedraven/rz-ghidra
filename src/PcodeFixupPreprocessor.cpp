// SPDX-FileCopyrightText: 2024 Crabtux <crabtux@mail.ustc.edu.cn>
// SPDX-License-Identifier: LGPL-3.0-or-later

#include "RizinLoadImage.h"
#include "RizinUtils.h"
#include "PcodeFixupPreprocessor.h"

#include <funcdata.hh>
#include <flow.hh>
#include <jumptable.hh>
#include <override.hh>
#include <unordered_set>
#include <vector>

using namespace ghidra;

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

static bool isExecutableTarget(RzCore *core, ut64 addr)
{
	if (addr == UT64_MAX || addr == 0)
		return false;
	RzBinObject *bobj = core->bin ? rz_bin_cur_object(core->bin) : nullptr;
	if (bobj) {
		RzBinSection *sec = rz_bin_get_section_at(bobj, addr, true);
		if (!sec || !(sec->perm & RZ_PERM_X))
			return false;
	}
	return true;
}

static bool isIndirectJumpOp(ut32 op_type)
{
	return op_type == RZ_ANALYSIS_OP_TYPE_UJMP ||
		op_type == RZ_ANALYSIS_OP_TYPE_RJMP ||
		op_type == RZ_ANALYSIS_OP_TYPE_MJMP ||
		op_type == RZ_ANALYSIS_OP_TYPE_IJMP ||
		op_type == RZ_ANALYSIS_OP_TYPE_IRJMP;
}

void PcodeFixupPreprocessor::collectRizinJumpTableHints(RzAnalysisFunction *function, RzCore *core, RizinArchitecture &arch, RizinJumpTableHints &out)
{
	if (!function || !function->bbs || !core || !core->analysis)
		return;
	AddrSpace *code_spc = arch.getDefaultCodeSpace();
	void **it;
	rz_pvector_foreach(function->bbs, it) {
		RzAnalysisBlock *bb = static_cast<RzAnalysisBlock *>(*it);
		if (!bb || !bb->ninstr)
			continue;
		ut64 term_addr = rz_analysis_block_get_op_addr(bb, bb->ninstr - 1);
		if (term_addr == UT64_MAX)
			continue;
		std::vector<Address> addrtable;
		std::unordered_set<ut64> seen_targets;
		ut64 sw_va = term_addr;
		if (bb->switch_op && bb->switch_op->cases) {
			sw_va = bb->switch_op->addr != UT64_MAX ? bb->switch_op->addr : term_addr;
			void **cit;
			rz_pvector_foreach(bb->switch_op->cases, cit) {
				RzAnalysisCaseOp *cop = static_cast<RzAnalysisCaseOp *>(*cit);
				if (!cop || !isExecutableTarget(core, cop->jump))
					continue;
				if (seen_targets.insert(cop->jump).second)
					addrtable.emplace_back(code_spc, cop->jump);
			}
		} else if (bb->jump != UT64_MAX && bb->fail != UT64_MAX && bb->jump != bb->fail &&
			isExecutableTarget(core, bb->jump) && isExecutableTarget(core, bb->fail)) {
			// Intra-block indirect-register branches (e.g., cmov-selected targets) may be stored
			// directly in bb->jump/bb->fail without creating a switch_op.
			RzAnalysisOp op;
			rz_analysis_op_init(&op);
			ut8 buf[32] = { 0 };
			int nread = rz_io_nread_at(core->io, term_addr, buf, sizeof(buf));
			if (nread > 0 &&
				rz_analysis_op(core->analysis, &op, term_addr, buf, nread, RZ_ANALYSIS_OP_MASK_BASIC) > 0 &&
				isIndirectJumpOp(op.type & RZ_ANALYSIS_OP_TYPE_MASK)) {
				addrtable.emplace_back(code_spc, bb->jump);
				addrtable.emplace_back(code_spc, bb->fail);
			}
			rz_analysis_op_fini(&op);
		}
		if (addrtable.size() >= 2 && addrtable.size() <= 512 && out.find(sw_va) == out.end()) {
			out.emplace(sw_va, std::move(addrtable));
		}
	}
}

void PcodeFixupPreprocessor::findReachedRizinJumpTables(Funcdata *func, const RizinJumpTableHints &hints,
	const std::unordered_set<ut64> &installed, const std::unordered_set<ut64> &poisoned,
	std::vector<ut64> &pending)
{
	if (!func || hints.empty())
		return;
	std::unordered_set<ut64> queued;
	// FlowInfo::truncateIndirectJump() rewrites unrecovered CPUI_BRANCHIND ops into
	// CPUI_CALLIND, CPUI_CALL, or CPUI_RETURN before fullloop begins; scan all four.
	static const OpCode kOps[] = { CPUI_BRANCHIND, CPUI_CALLIND, CPUI_CALL, CPUI_RETURN };
	for (OpCode opc : kOps) {
		for (auto iter = func->beginOp(opc); iter != func->endOp(opc); ++iter) {
			PcodeOp *op = *iter;
			if (!op || op->isDead())
				continue;
			ut64 va = op->getAddr().getOffset();
			if (installed.count(va) || poisoned.count(va) || !queued.insert(va).second)
				continue;
			if (hints.find(va) == hints.end())
				continue;
			if (opc == CPUI_BRANCHIND) {
				JumpTable *existing = func->findJumpTable(op);
				if (existing && !existing->isPartial() && existing->numEntries() >= 2)
					continue;
			}
			pending.push_back(va);
		}
	}
}

void PcodeFixupPreprocessor::installRizinJumpTableOverride(Funcdata *func, RizinArchitecture &arch, ut64 sw_va,
	const std::vector<Address> &targets)
{
	if (!func || targets.size() < 2)
		return;
	Address sw_addr(arch.getDefaultCodeSpace(), sw_va);
	for (int4 i = 0; i < func->numJumpTables(); ++i) {
		JumpTable *existing = func->getJumpTable(i);
		if (existing && existing->getOpAddress() == sw_addr) {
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
	for (int4 i = 0; i < func->numJumpTables(); ++i) {
		JumpTable *jt = func->getJumpTable(i);
		if (jt && jt->getOpAddress() == sw_addr) {
			func->removeJumpTable(jt);
			return;
		}
	}
}

void PcodeFixupPreprocessor::applyRizinCfgHints(RzAnalysisFunction *function, Funcdata *func, RzCore *core, RizinArchitecture &arch)
{
	if (!function || !function->bbs || !func || !core || !core->analysis)
		return;
	AddrSpace *code_spc = arch.getDefaultCodeSpace();
	void **it;
	rz_pvector_foreach(function->bbs, it) {
		RzAnalysisBlock *bb = static_cast<RzAnalysisBlock *>(*it);
		if (!bb || !bb->ninstr)
			continue;
		ut64 term_addr = rz_analysis_block_get_op_addr(bb, bb->ninstr - 1);
		if (term_addr == UT64_MAX)
			continue;
		RzAnalysisHint *hint = rz_analysis_hint_get(core->analysis, term_addr);
		if (!hint)
			continue;
		if (hint->jump != UT64_MAX)
		{
			RzAnalysisOp op;
			rz_analysis_op_init(&op);
			ut8 buf[32] = { 0 };
			int nread = rz_io_nread_at(core->io, term_addr, buf, sizeof(buf));
			if (nread > 0 &&
				rz_analysis_op(core->analysis, &op, term_addr, buf, nread, RZ_ANALYSIS_OP_MASK_BASIC) > 0)
			{
				ut32 op_type = op.type & RZ_ANALYSIS_OP_TYPE_MASK;
				Address from_addr(code_spc, term_addr);
				Address to_addr(code_spc, hint->jump);
				if (op_type == RZ_ANALYSIS_OP_TYPE_RET)
				{
					func->getOverride().insertFlowOverride(from_addr, Override::BRANCH);
					func->getOverride().insertForceGoto(from_addr, to_addr);
				}
				else if (op_type == RZ_ANALYSIS_OP_TYPE_CJMP || isIndirectJumpOp(op_type))
				{
					func->getOverride().insertForceGoto(from_addr, to_addr);
				}
			}
			rz_analysis_op_fini(&op);
		}
		rz_analysis_hint_free(hint);
	}
}
