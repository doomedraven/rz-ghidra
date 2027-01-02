// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

#ifndef RZ_GHIDRA_DEOBF_EXPR_EVAL_H
#define RZ_GHIDRA_DEOBF_EXPR_EVAL_H

#include <block.hh>
#include <funcdata.hh>
#include <jumptable.hh>
#include <varnode.hh>

namespace rz_ghidra_deobf {

constexpr int kMaxExprDepth = 12;
constexpr int kMaxStateVars = 2;

struct StateEnv {
	const ghidra::Varnode *vns[kMaxStateVars] = { nullptr, nullptr };
	ghidra::uintb vals[kMaxStateVars] = { 0, 0 };
	int count = 0;
};

ghidra::uintb maskForSize(ghidra::int4 size);
ghidra::intb signExtend(ghidra::uintb val, ghidra::int4 size);

/**
 * \brief Evaluate a pure SSA Varnode expression under constant bindings \p env.
 *
 * Uses per-evaluation DAG memoization. When \p ro_data is non-null, permits
 * read-only mapped memory loads (guarded by arch->readonlypropagate and mapped
 * bounds checks) and strictly loop-invariant constant CPUI_MULTIEQUAL phis.
 */
bool evalExprWithState(
	const ghidra::Varnode *vn,
	const StateEnv &env,
	ghidra::uintb &out,
	const ghidra::Funcdata *ro_data = nullptr);

/**
 * \brief Evaluate a strictly constant SSA Varnode expression (no state bindings,
 *        no memory loads).
 */
bool evalConstOnly(const ghidra::Varnode *vn, ghidra::uintb &out);

/**
 * \brief Prove that a CPUI_MULTIEQUAL (possibly across nested loop-header phis)
 *        is strictly loop-invariant with a single constant value \p out.
 */
bool evalConstLoopPhi(
	const ghidra::Varnode *root,
	const ghidra::Funcdata &ro_data,
	int depth,
	ghidra::uintb &out);

/**
 * \brief Fail-closed lookup of a recovered, labelled JumpTable target block for
 *        \p label_val.
 *
 * Rejects partial jump tables, tables with any JumpValues::NO_LABEL entry, or
 * conflicting target mappings. Falls back to jt->getDefaultBlock() only when
 * jt->hasFoldedDefault() is true.
 */
const ghidra::BlockBasic *lookupJumpTableTarget(
	const ghidra::JumpTable *jt,
	const ghidra::BlockBasic *bb,
	ghidra::uintb label_val);

} // namespace rz_ghidra_deobf

#endif // RZ_GHIDRA_DEOBF_EXPR_EVAL_H
