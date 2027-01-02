// SPDX-FileCopyrightText: 2019-2021 Florian Märkl <info@florianmaerkl.de>
// SPDX-License-Identifier: LGPL-3.0-or-later

#ifndef RZ_GHIDRA_RizinARCHITECTURE_H
#define RZ_GHIDRA_RizinARCHITECTURE_H

#include "architecture.hh"
#include "sleigh_arch.hh"

#include "RzCoreMutex.h"
#include "deobf/DeobfMbaRules.h"

class RizinTypeFactory;
typedef struct rz_core_t RzCore;

class RizinArchitecture : public ghidra::SleighArchitecture
{
	private:
		mutable RzCoreMutex coreMutex;

		RizinTypeFactory *rizinTypeFactory = nullptr;
		std::map<std::string, ghidra::VarnodeData> registers;
		std::vector<std::string> warnings;

		bool rawptr = false;
		bool has_target_fcn = false;
		ghidra::uintb target_fcn_addr = 0;
		rz_ghidra_deobf::DeobfOptions deobf_opts;

		void loadRegisters(const ghidra::Translate *translate);

	public:
		using ghidra::SleighArchitecture::collectSpecFiles;

		explicit RizinArchitecture(RzCore *core, const std::string &sleigh_id);

		RzCoreMutex *getCore() { return &coreMutex; }

		RizinTypeFactory *getTypeFactory() const { return rizinTypeFactory; }

		ghidra::ProtoModel *protoModelFromRizinCC(const char *cc);
		ghidra::Address registerAddressFromRizinReg(const char *regname);

		void addWarning(const std::string &warning)	{ warnings.push_back(warning); }
		void clearWarnings() { warnings.clear(); }
		const std::vector<std::string> getWarnings() const { return warnings; }
		ghidra::ContextDatabase *getContextDatabase();

		void setRawPtr(bool rawptr) { this->rawptr = rawptr; }
		void setTargetFunctionAddr(ghidra::uintb addr) { this->has_target_fcn = true; this->target_fcn_addr = addr; }
		bool isTargetFunction(ghidra::uintb addr) const { return !has_target_fcn || addr == target_fcn_addr; }
		bool checkInterrupt(void) const override;
		void setDeobfOptions(const rz_ghidra_deobf::DeobfOptions &opts) { this->deobf_opts = opts; }

	protected:
		ghidra::Translate *buildTranslator(ghidra::DocumentStorage &store) override;
		void buildLoader(ghidra::DocumentStorage &store) override;
		ghidra::Scope *buildDatabase(ghidra::DocumentStorage &store) override;
		void buildTypegrp(ghidra::DocumentStorage &store) override;
		void buildCoreTypes(ghidra::DocumentStorage &store) override;
		void buildCommentDB(ghidra::DocumentStorage &store) override;
		void postSpecFile() override;
		void buildAction(ghidra::DocumentStorage &store) override;
};


#endif //RZ_GHIDRA_RizinARCHITECTURE_H
