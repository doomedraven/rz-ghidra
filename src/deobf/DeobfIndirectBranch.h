// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

#ifndef RZ_GHIDRA_DEOBF_INDIRECT_BRANCH_H
#define RZ_GHIDRA_DEOBF_INDIRECT_BRANCH_H

#include <action.hh>
#include <funcdata.hh>

#include <string>

namespace rz_ghidra_deobf {

/**
 * \brief Folds 2-target indirect branches (CPUI_BRANCHIND) driven by a single
 *        boolean or 2-constant MULTIEQUAL selector (including RO delta-table
 *        lookups) into clean CPUI_CBRANCH operations.
 */
class ActionDeobfIndirectBranch : public ghidra::Action {
	int total_rewrites = 0;
	static constexpr int max_rewrites = 128;

public:
	explicit ActionDeobfIndirectBranch(const std::string &g)
		: ghidra::Action(0, "deobf_indbranch", g) {}

	ghidra::Action *clone(const ghidra::ActionGroupList &grouplist) const override {
		if (!grouplist.contains(getGroup())) {
			return nullptr;
		}
		return new ActionDeobfIndirectBranch(getGroup());
	}

	void reset(ghidra::Funcdata &data) override {
		ghidra::Action::reset(data);
		total_rewrites = 0;
	}

	ghidra::int4 apply(ghidra::Funcdata &data) override;
};

} // namespace rz_ghidra_deobf

#endif // RZ_GHIDRA_DEOBF_INDIRECT_BRANCH_H
