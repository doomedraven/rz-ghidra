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
	if (bobj && bobj->sections && !rz_pvector_empty(bobj->sections)) {
		RzBinSection *sec = rz_bin_get_section_at(bobj, addr, true);
		if (!sec || !(sec->perm & RZ_PERM_X))
			return false;
		return true;
	}
	if (core->io) {
		RzIOMap *map = core->io->va ? rz_io_map_get(core->io, addr) : rz_io_map_get_paddr(core->io, addr);
		if (map && !(map->perm & RZ_PERM_X))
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
	bool ok = rz_analysis_op(core->analysis, &op, addr, buf, nread, RZ_ANALYSIS_OP_MASK_BASIC) > 0 &&
		isIndirectJumpOp(op.type & RZ_ANALYSIS_OP_TYPE_MASK);
	rz_analysis_op_fini(&op);
	return ok;
}

static bool extractJumpTableHintFromBlock(RzAnalysisBlock *bb, RzCore *core, RizinArchitecture &arch,
	ut64 &sw_va_out, std::vector<Address> &targets_out)
{
	if (!bb || !bb->ninstr || !core || !core->analysis)
		return false;
	ut64 term_addr = rz_analysis_block_get_op_addr(bb, bb->ninstr - 1);
	if (term_addr == UT64_MAX)
		return false;
	AddrSpace *code_spc = arch.getDefaultCodeSpace();
	targets_out.clear();
	std::unordered_set<ut64> seen_targets;
	ut64 sw_va = term_addr;
	if (bb->switch_op && bb->switch_op->cases) {
		sw_va = bb->switch_op->addr != UT64_MAX ? bb->switch_op->addr : term_addr;
		if (!isIndirectJumpAt(core, sw_va))
			return false;
		void **cit;
		rz_pvector_foreach(bb->switch_op->cases, cit) {
			RzAnalysisCaseOp *cop = static_cast<RzAnalysisCaseOp *>(*cit);
			if (!cop || !isExecutableTarget(core, cop->jump))
				continue;
			if (seen_targets.insert(cop->jump).second)
				targets_out.emplace_back(code_spc, cop->jump);
		}
	} else if (bb->jump != UT64_MAX && bb->fail != UT64_MAX && bb->jump != bb->fail &&
		isExecutableTarget(core, bb->jump) && isExecutableTarget(core, bb->fail)) {
		// Intra-block indirect-register branches (e.g., cmov-selected targets) may be stored
		// directly in bb->jump/bb->fail without creating a switch_op.
		if (isIndirectJumpAt(core, term_addr)) {
			targets_out.emplace_back(code_spc, bb->jump);
			targets_out.emplace_back(code_spc, bb->fail);
		}
	}
	if (targets_out.size() < 2 || targets_out.size() > 512) {
		targets_out.clear();
		return false;
	}
	sw_va_out = sw_va;
	return true;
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

static bool isLikelyNoReturnName(const char *name)
{
	if (!name || !*name)
		return false;
	if (!strncmp(name, "sym.imp.", 8))
		name += 8;
	else if (!strncmp(name, "sym.go.", 7))
		name += 7;
	else if (!strncmp(name, "sym.", 4))
		name += 4;
	else if (!strncmp(name, "reloc.", 6))
		name += 6;
	if (*name == '_')
		name++;
	if (!strncmp(name, "runtime.goPanic", 15) ||
		!strncmp(name, "runtime.panic", 13) ||
		!strncmp(name, "runtime.throw", 13) ||
		!strncmp(name, "runtime.fatal", 13) ||
		!strncmp(name, "runtime.exit", 12) ||
		!strncmp(name, "os.Exit", 7) ||
		!strncmp(name, "syscall.Exit", 12)) {
		return true;
	}
	static const char *const kNoRet[] = {
		"exit", "_exit", "Exit", "abort", "ExitProcess", "TerminateProcess",
		"FatalExit", "FatalAppExitA", "FatalAppExitW", "__fastfail",
		"_CxxThrowException", "CxxThrowException", "__stack_chk_fail",
		"__assert_fail", "RaiseException", "RtlRaiseException", "longjmp",
	};
	for (const char *s : kNoRet) {
		if (!strcmp(name, s))
			return true;
	}
	return false;
}

static bool isNoReturnCallTarget(RzCore *core, ut64 addr)
{
	if (!core || !core->analysis || addr == UT64_MAX || addr == 0)
		return true;
	if (rz_analysis_noreturn_at(core->analysis, addr))
		return true;
	RzAnalysisFunction *callee = rz_analysis_get_function_at(core->analysis, addr);
	if (callee && (callee->is_noreturn || isLikelyNoReturnName(callee->name)))
		return true;
	RzBinReloc *rel = rz_core_get_reloc_to(core, addr);
	if (rel && rel->import && isLikelyNoReturnName(rel->import->name))
		return true;
	if (core->flags) {
		const RzList *flags = rz_flag_get_list(core->flags, addr);
		if (flags) {
			RzListIter *iter;
			void *pos;
			rz_list_foreach(flags, iter, pos) {
				auto *fi = static_cast<RzFlagItem *>(pos);
				if (isLikelyNoReturnName(fi->name) || isLikelyNoReturnName(fi->realname))
					return true;
			}
		}
	}
	return false;
}

static bool blockStopsLinearFlow(RzCore *core, RzAnalysisBlock *bb)
{
	if (!core || !core->analysis || !bb || !bb->ninstr)
		return true;
	for (size_t i = 0; i < bb->ninstr; ++i) {
		ut64 ia = rz_analysis_block_get_op_addr(bb, i);
		if (ia == UT64_MAX || hasRizinJumpHint(core, ia))
			return true;
		ut8 buf[32] = { 0 };
		int nread = rz_io_nread_at(core->io, ia, buf, sizeof(buf));
		if (nread <= 0)
			return true;
		RzAnalysisOp op;
		rz_analysis_op_init(&op);
		int sz = rz_analysis_op(core->analysis, &op, ia, buf, nread, RZ_ANALYSIS_OP_MASK_BASIC);
		ut32 op_type = op.type & RZ_ANALYSIS_OP_TYPE_MASK;
		bool stops = sz <= 0 ||
			op_type == RZ_ANALYSIS_OP_TYPE_RCALL ||
			op_type == RZ_ANALYSIS_OP_TYPE_IRCALL ||
			op_type == RZ_ANALYSIS_OP_TYPE_CCALL ||
			op_type == RZ_ANALYSIS_OP_TYPE_UCCALL ||
			op_type == RZ_ANALYSIS_OP_TYPE_SWI ||
			op_type == RZ_ANALYSIS_OP_TYPE_TRAP ||
			op_type == RZ_ANALYSIS_OP_TYPE_ILL ||
			op_type == RZ_ANALYSIS_OP_TYPE_UNK ||
			op_type == RZ_ANALYSIS_OP_TYPE_RET;
		if (!stops && op_type == RZ_ANALYSIS_OP_TYPE_CALL) {
			if (op.jump == UT64_MAX || isNoReturnCallTarget(core, op.jump))
				stops = true;
		} else if (!stops && (op_type == RZ_ANALYSIS_OP_TYPE_UCALL || op_type == RZ_ANALYSIS_OP_TYPE_ICALL)) {
			// Allow RIP-relative / static IAT slot calls when the target is not noreturn.
			if (op.ptr == UT64_MAX || op.ptr == 0 || isNoReturnCallTarget(core, op.ptr))
				stops = true;
		}
		if (!stops && i + 1 == bb->ninstr && op_type == RZ_ANALYSIS_OP_TYPE_JMP &&
			op.jump != UT64_MAX && rz_core_get_reloc_to(core, op.jump) != nullptr) {
			stops = true;
		}
		rz_analysis_op_fini(&op);
		if (stops)
			return true;
	}
	return false;
}

void PcodeFixupPreprocessor::collectRizinJumpTableHints(RzAnalysisFunction *function, RzCore *core, RizinArchitecture &arch, RizinJumpTableHints &out)
{
	if (!function || !function->bbs || !core || !core->analysis)
		return;
	void **it;
	rz_pvector_foreach(function->bbs, it) {
		RzAnalysisBlock *bb = static_cast<RzAnalysisBlock *>(*it);
		ut64 sw_va = UT64_MAX;
		std::vector<Address> addrtable;
		if (extractJumpTableHintFromBlock(bb, core, arch, sw_va, addrtable) && out.find(sw_va) == out.end()) {
			out.emplace(sw_va, std::move(addrtable));
		}
	}
}

void PcodeFixupPreprocessor::collectEntryLinearJumpTables(RzAnalysisFunction *function, RzCore *core, RizinArchitecture &arch,
	RizinJumpTableHints &hints, std::vector<ut64> &pending)
{
	if (!function || !core || !core->analysis)
		return;
	std::unordered_map<ut64, RzAnalysisBlock *> bb_by_addr;
	if (function->bbs) {
		void **it;
		rz_pvector_foreach(function->bbs, it) {
			RzAnalysisBlock *bb = static_cast<RzAnalysisBlock *>(*it);
			if (bb)
				bb_by_addr.emplace(bb->addr, bb);
		}
	}
	// Follow strictly linear, unconditional, non-noreturn hops from function->addr
	// (max 8 hops) so entry switches after prologue calls are seeded at Wave 0 before
	// Ghidra's native JumpBasic runs.
	std::unordered_set<ut64> visited;
	ut64 cur = function->addr;
	for (int hop = 0; hop < 8 && cur != UT64_MAX; ++hop) {
		if (!visited.insert(cur).second)
			break;
		RzAnalysisBlock *bb = nullptr;
		auto found = bb_by_addr.find(cur);
		if (found != bb_by_addr.end()) {
			bb = found->second;
		} else if (!rz_analysis_noreturn_at(core->analysis, cur) && !rz_core_get_reloc_to(core, cur)) {
			bb = rz_analysis_get_block_at(core->analysis, cur);
		}
		if (!bb || !bb->ninstr || blockStopsLinearFlow(core, bb))
			break;
		ut64 sw_va = UT64_MAX;
		std::vector<Address> extracted;
		if (extractJumpTableHintFromBlock(bb, core, arch, sw_va, extracted)) {
			if (hints.find(sw_va) == hints.end())
				hints.emplace(sw_va, std::move(extracted));
			pending.push_back(sw_va);
			break;
		}
		if (bb->fail != UT64_MAX || bb->jump == UT64_MAX)
			break;
		cur = bb->jump;
	}
}

void PcodeFixupPreprocessor::findReachedRizinJumpTables(Funcdata *func, RzCore *core, RizinArchitecture &arch,
	RizinJumpTableHints &hints,
	const std::unordered_set<ut64> &installed, const std::unordered_set<ut64> &poisoned,
	std::vector<ut64> &pending)
{
	if (!func || !core || !core->analysis)
		return;
	std::unordered_set<ut64> queued(pending.begin(), pending.end());
	// FlowInfo::truncateIndirectJump() rewrites unrecovered CPUI_BRANCHIND ops into
	// CPUI_CALLIND, CPUI_CALL, or CPUI_RETURN before fullloop begins; scan all four
	// via beginOpAlive() (PcodeOpBank::begin(OpCode) only indexes LOAD/STORE/RETURN/CALLOTHER).
	for (auto iter = func->beginOpAlive(); iter != func->endOpAlive(); ++iter) {
		PcodeOp *op = *iter;
		if (!op || op->isDead())
			continue;
		OpCode opc = op->code();
		if (opc != CPUI_BRANCHIND && opc != CPUI_CALLIND && opc != CPUI_CALL && opc != CPUI_RETURN)
			continue;
		ut64 va = op->getAddr().getOffset();
		if (installed.count(va) || poisoned.count(va) || !queued.insert(va).second)
			continue;
		if (hasRizinJumpHint(core, va))
			continue;
		if (hints.find(va) == hints.end()) {
			// Lazily inspect analysis blocks at this reached indirect-branch site so
			// tail-merged / shared blocks outside function->bbs also receive hints.
			RzList *blks = rz_analysis_get_blocks_in(core->analysis, va);
			if (blks) {
				void *it_b;
				RzListIter *liter;
				rz_list_foreach(blks, liter, it_b) {
					RzAnalysisBlock *bb = static_cast<RzAnalysisBlock *>(it_b);
					ut64 sw_va = UT64_MAX;
					std::vector<Address> targets;
					if (extractJumpTableHintFromBlock(bb, core, arch, sw_va, targets) && sw_va == va) {
						hints.emplace(sw_va, std::move(targets));
						break;
					}
				}
				rz_list_free(blks);
			}
		}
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

void PcodeFixupPreprocessor::pruneUnreachedJumpTableOverrides(Funcdata *func, std::unordered_set<ut64> &installed)
{
	if (!func)
		return;
	std::vector<JumpTable *> unreached;
	for (int4 i = 0; i < func->numJumpTables(); ++i) {
		JumpTable *jt = func->getJumpTable(i);
		if (!jt || !jt->isOverride())
			continue;
		PcodeOp *ind = jt->getIndirectOp();
		if (!ind || ind->isDead())
			unreached.push_back(jt);
	}
	for (JumpTable *jt : unreached) {
		installed.erase(jt->getOpAddress().getOffset());
		func->removeJumpTable(jt);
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
