// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

#ifndef RZ_GHIDRA_DEOBF_MBA_RULES_H
#define RZ_GHIDRA_DEOBF_MBA_RULES_H

#include <action.hh>
#include <funcdata.hh>

#include <vector>

namespace rz_ghidra_deobf {

struct DeobfOptions {
	bool enabled = false;
	bool mba = true;
	bool opaque = true;
	bool deflatten = true;
	bool z3 = false;
	bool jumptable = true;
};

/**
 * \brief Append clean-room algebraic MBA simplification rules to \p out
 *        (e.g. Architecture::extra_pool_rules before ActionDatabase::universalAction()).
 */
void appendMbaRules(std::vector<ghidra::Rule *> &out);

/**
 * \brief Register clean-room algebraic MBA simplification rules into \p pool.
 */
void registerMbaRules(ghidra::ActionPool *pool);

} // namespace rz_ghidra_deobf

#endif // RZ_GHIDRA_DEOBF_MBA_RULES_H
