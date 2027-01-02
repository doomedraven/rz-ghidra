// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

#ifndef RZ_GHIDRA_DEOBF_DEFLATTEN_H
#define RZ_GHIDRA_DEOBF_DEFLATTEN_H

#include <address.hh>
#include <funcdata.hh>

#include <vector>

namespace rz_ghidra_deobf {

struct DeflattenBlockKey {
	ghidra::Address start;
	ghidra::Address stop;
};

struct DeflattenStateStorage {
	ghidra::Address addr;
	ghidra::int4 size = 0;
	bool live_outside = false;
};

struct DeflattenEdgeRedirect {
	ghidra::Address src_start;
	ghidra::Address src_stop;
	ghidra::Address src_op_addr;
	ghidra::Address src_parent_start;
	ghidra::int4 src_parent_out_slot = -1;
	bool src_is_entry = false;
	ghidra::Address old_dst_start;
	ghidra::Address old_dst_stop;
	ghidra::Address new_dst_start;
	ghidra::Address new_dst_stop;
};

struct DeflattenPlan {
	ghidra::Address header_start;
	ghidra::Address header_stop;
	std::vector<DeflattenStateStorage> state_storages;
	std::vector<DeflattenBlockKey> skipped_blocks;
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
 * Validates all block endpoints, raw pre-SSA purity of all bypassed blocks,
 * and deadness of skipped writes before mutating any edges. Returns true if
 * the CFG was rewritten, or false (leaving the CFG untouched) on mismatch.
 */
bool applyDeflattenPlan(ghidra::Funcdata &data, const DeflattenPlan &plan);

} // namespace rz_ghidra_deobf

#endif // RZ_GHIDRA_DEOBF_DEFLATTEN_H
