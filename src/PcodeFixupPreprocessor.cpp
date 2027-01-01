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
		if (bb->switch_op && bb->switch_op->cases) {
			std::vector<Address> addrtable;
			std::unordered_set<ut64> seen_targets;
			RzBinObject *bobj = core->bin ? rz_bin_cur_object(core->bin) : nullptr;
			void **cit;
			rz_pvector_foreach(bb->switch_op->cases, cit) {
				RzAnalysisCaseOp *cop = static_cast<RzAnalysisCaseOp *>(*cit);
				if (!cop || cop->jump == UT64_MAX)
					continue;
				if (bobj) {
					RzBinSection *sec = rz_bin_get_section_at(bobj, cop->jump, true);
					if (!sec || !(sec->perm & RZ_PERM_X))
						continue;
				}
				if (seen_targets.insert(cop->jump).second)
					addrtable.emplace_back(code_spc, cop->jump);
			}
			if (addrtable.size() >= 2 && addrtable.size() <= 512) {
				ut64 sw_va = bb->switch_op->addr != UT64_MAX ? bb->switch_op->addr : term_addr;
				Address sw_addr(code_spc, sw_va);
				JumpTable *jt = func->installJumpTable(sw_addr);
				if (jt)
					jt->setOverride(addrtable, Address(), 0, 0);
			}
		}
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
				else if (op_type == RZ_ANALYSIS_OP_TYPE_CJMP ||
					op_type == RZ_ANALYSIS_OP_TYPE_UJMP ||
					op_type == RZ_ANALYSIS_OP_TYPE_RJMP ||
					op_type == RZ_ANALYSIS_OP_TYPE_MJMP ||
					op_type == RZ_ANALYSIS_OP_TYPE_IJMP ||
					op_type == RZ_ANALYSIS_OP_TYPE_IRJMP)
				{
					func->getOverride().insertForceGoto(from_addr, to_addr);
				}
			}
			rz_analysis_op_fini(&op);
		}
		rz_analysis_hint_free(hint);
	}
}
