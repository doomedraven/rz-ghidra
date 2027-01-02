// SPDX-FileCopyrightText: 2024 Crabtux <crabtux@mail.ustc.edu.cn>
// SPDX-License-Identifier: LGPL-3.0-or-later

#ifndef PCODE_PREPROCESSOR_H
#define PCODE_PREPROCESSOR_H

#include "RizinArchitecture.h"

#include <rz_core.h>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using RizinJumpTableHints = std::unordered_map<ut64, std::vector<ghidra::Address>>;

class PcodeFixupPreprocessor
{
	public:
		static void fixupSharedReturnJumpToRelocs(RzAnalysisFunction *function, ghidra::Funcdata *func, RzCore *core, RizinArchitecture &arch);
		static void applyRizinCfgHints(RzAnalysisFunction *function, ghidra::Funcdata *func, RzCore *core, RizinArchitecture &arch);
		static void collectRizinJumpTableHints(RzAnalysisFunction *function, ghidra::Funcdata *func, RzCore *core, RizinArchitecture &arch, RizinJumpTableHints &out);
		static ut64 findEntryBlockJumpTable(RzAnalysisFunction *function, ghidra::Funcdata *func, RzCore *core, RizinArchitecture &arch, const RizinJumpTableHints &hints);
		static void findReachedRizinJumpTables(ghidra::Funcdata *func, RizinArchitecture &arch,
			RizinJumpTableHints &hints,
			const std::unordered_set<ut64> &installed, const std::unordered_set<ut64> &poisoned,
			std::unordered_set<ut64> &checked_non_jt_vas,
			std::vector<ut64> &pending);
		static void installRizinJumpTableOverride(ghidra::Funcdata *func, RizinArchitecture &arch, ut64 sw_va,
			const std::vector<ghidra::Address> &targets);
		static void removeRizinJumpTableOverride(ghidra::Funcdata *func, RizinArchitecture &arch, ut64 sw_va);
		static void pruneUnreachedJumpTableOverrides(ghidra::Funcdata *func,
			std::unordered_set<ut64> &installed, std::unordered_set<ut64> &poisoned);
};

#endif
