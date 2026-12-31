// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

#ifndef RZ_GHIDRA_DEOBF_DEFLATTEN_H
#define RZ_GHIDRA_DEOBF_DEFLATTEN_H

#include <address.hh>
#include <funcdata.hh>

#include <vector>

namespace rz_ghidra_deobf {

struct DeflattenEdgeRedirect {
	ghidra::Address src_start;
	ghidra::Address src_stop;
	ghidra::Address src_op_addr;
	ghidra::Address src_parent_start;
	ghidra::int4 src_parent_out_slot = -1;
	ghidra::Address old_dst_start;
	ghidra::Address new_dst_start;
};

struct DeflattenPlan {
	ghidra::Address header_start;
	std::vector<DeflattenEdgeRedirect> redirects;

	bool empty() const { return redirects.empty(); }
};

/**
 * \brief Analyze a post-SSA Funcdata for a sound constant-state control-flow
 *        flattening (CFF) dispatcher and compute a fail-closed CFG rewrite plan.
 *
 * Returns an empty plan if no sound CFF dispatcher is proven.
 */
DeflattenPlan analyzeDeflattenPlan(ghidra::Funcdata &data);

/**
 * \brief Apply a verified DeflattenPlan to a fresh pre-SSA Funcdata (after
 *        ActionStart and before ActionHeritage).
 *
 * Validates all block endpoints before mutating any edges. Returns true if
 * the CFG was rewritten, or false (leaving the CFG untouched) on mismatch.
 */
bool applyDeflattenPlan(ghidra::Funcdata &data, const DeflattenPlan &plan);

} // namespace rz_ghidra_deobf

#endif // RZ_GHIDRA_DEOBF_DEFLATTEN_H
