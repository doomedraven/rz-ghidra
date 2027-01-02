// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

#ifndef RZ_GHIDRA_DEOBF_Z3_MBA_H
#define RZ_GHIDRA_DEOBF_Z3_MBA_H

#include <action.hh>
#include <funcdata.hh>

#include <cstdint>
#include <unordered_map>

namespace rz_ghidra_deobf {

/**
 * \brief Optional Z3 equivalence-verified MBA synthesis pass (ghidra.deobf.z3).
 *
 * Targets residual high-complexity integer/bitwise expression trees remaining
 * after syntactic MBA rules. Evaluates candidate templates on sample vectors
 * and requires a formal Z3 bitvector unsat equivalence proof (bounded per-query
 * timeout and per-function query cap) before rewriting P-code.
 *
 * When compiled without RZ_GHIDRA_ENABLE_Z3, this action is a clean no-op.
 */
class ActionDeobfZ3Mba : public ghidra::Action {
	private:
		int queries_used = 0;
		bool warned_unavailable = false;
		std::unordered_map<const ghidra::PcodeOp *, uint64_t> failed_roots;

	public:
		explicit ActionDeobfZ3Mba(const std::string &g)
			: ghidra::Action(0, "deobf_z3_mba", g) {}

		ghidra::Action *clone(const ghidra::ActionGroupList &grouplist) const override
		{
			if (!grouplist.contains(getGroup()))
				return nullptr;
			return new ActionDeobfZ3Mba(getGroup());
		}

		void reset(ghidra::Funcdata &data) override
		{
			ghidra::Action::reset(data);
			queries_used = 0;
			warned_unavailable = false;
			failed_roots.clear();
		}

		ghidra::int4 apply(ghidra::Funcdata &data) override;
};

} // namespace rz_ghidra_deobf

#endif // RZ_GHIDRA_DEOBF_Z3_MBA_H
