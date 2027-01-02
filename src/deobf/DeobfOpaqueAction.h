// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

#ifndef RZ_GHIDRA_DEOBF_OPAQUE_ACTION_H
#define RZ_GHIDRA_DEOBF_OPAQUE_ACTION_H

#include <action.hh>
#include <funcdata.hh>

namespace rz_ghidra_deobf {

/**
 * \brief Ghidra Action that proves constant CPUI_CBRANCH opaque predicates via
 * sound KnownBits, signed/unsigned bounds, relational identities, and a sound
 * mod-8 / overflow-checked mod-3 residue lattice, removing dead branches via
 * Funcdata::removeBranch().
 */
class ActionDeobfOpaque : public ghidra::Action {
	ghidra::int4 max_rewrites;
	ghidra::int4 total_rewrites;

public:
	explicit ActionDeobfOpaque(const std::string &g, ghidra::int4 cap = 256)
		: ghidra::Action(0, "deobf_opaque", g), max_rewrites(cap), total_rewrites(0) {}

	ghidra::Action *clone(const ghidra::ActionGroupList &grouplist) const override {
		if (!grouplist.contains(getGroup())) {
			return nullptr;
		}
		return new ActionDeobfOpaque(getGroup(), max_rewrites);
	}

	void reset(ghidra::Funcdata &data) override {
		ghidra::Action::reset(data);
		total_rewrites = 0;
	}

	ghidra::int4 apply(ghidra::Funcdata &data) override;
};

} // namespace rz_ghidra_deobf

#endif // RZ_GHIDRA_DEOBF_OPAQUE_ACTION_H
