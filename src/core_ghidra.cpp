// SPDX-FileCopyrightText: 2019-2021 Florian Märkl <info@florianmaerkl.de>
// SPDX-FileCopyrightText: 2020 FXTi <zjxiang1998@gmail.com>
// SPDX-FileCopyrightText: 2020 Nirmal Manoj <nimmumanoj@gmail.com>
// SPDX-FileCopyrightText: 2019 Vasil Sarafov <vasil.sarafov@gmail.com>
// SPDX-License-Identifier: LGPL-3.0-or-later

#include "RizinArchitecture.h"
#include "RizinPrintC.h"
#include "CodeXMLParse.h"
#include "ArchMap.h"
#include "PcodeFixupPreprocessor.h"
#include "deobf/DeobfDeflatten.h"
#include "rz_ghidra.h"
#include "rz_ghidra_internal.h"

// Windows clash
#ifdef restrict
#undef restrict
#endif

#include <libdecomp.hh>
#include <printc.hh>

#include <rz_core.h>

#include <cstring>
#include <vector>
#include <mutex>

using namespace ghidra;

#define CMD_PREFIX "pdg"
#define CFG_PREFIX "ghidra"

class ConfigBase
{
	private:
		static std::vector<ConfigBase *> vars_all;

	protected:
		const std::string name;
		const std::string desc;

		virtual ~ConfigBase() {};
		ConfigBase(std::string var, const char* desc) : name(CFG_PREFIX "." + var), desc(desc) { vars_all.push_back(this); };

	public:
		const char *GetName() const	{ return name.c_str(); }
		const char *GetDesc() const	{ return desc.c_str(); }

		virtual void Add(RzConfig *cfg) = 0;

		static const std::vector<ConfigBase *> &GetAll()	{ return vars_all; }
};

std::vector<ConfigBase *> ConfigBase::vars_all;

class ConfigBool : ConfigBase
{
	private:
		bool defval;

	public:
		ConfigBool(std::string var, const bool defval, const char *desc)
			: ConfigBase(var, desc), defval(defval) {}

		bool Get(RzConfig *cfg) const		{ return rz_config_get_bool(cfg, name.c_str()); };
		void Set(RzConfig *cfg, bool value)	{ rz_config_set_bool(cfg, name.c_str(), value); };
		void Add(RzConfig *cfg)				{ rz_config_add_bool(cfg, name.c_str(), desc.c_str(), defval); };
};

class ConfigInt : ConfigBase
{
	private:
		ut64 defval;

	public:
		ConfigInt(std::string var, const ut64 defval, const char *desc)
			: ConfigBase(var, desc), defval(defval) {}

		ut64 Get(RzConfig *cfg) const		{ return rz_config_get_integer(cfg, name.c_str()); };
		void Set(RzConfig *cfg, ut64 value)	{ rz_config_set_integer(cfg, name.c_str(), value); };
		void Add(RzConfig *cfg)				{ rz_config_add_integer(cfg, name.c_str(), desc.c_str(), defval); };
};

class ConfigStr : ConfigBase
{
	private:
		std::string defval;

	public:
		ConfigStr(std::string var, const std::string defval, const char *desc)
			: ConfigBase(var, desc), defval(defval) {}

		std::string Get(RzConfig *cfg) const		{ return rz_config_get_string(cfg, name.c_str()); };
		void Set(RzConfig *cfg, std::string value)	{ rz_config_set_string(cfg, name.c_str(), value.c_str()); };
		void Add(RzConfig *cfg)						{ rz_config_add_string(cfg, name.c_str(), desc.c_str(), defval.c_str()); };
};

class ConfigBind : public ConfigBase
{
	private:
		RzConfigBindGet get;
		RzConfigBindSet set;
		RzConfigBindOpts opts;
		std::string bind_value;

	public:
		ConfigBind(std::string var, const char *desc, RzConfigBindGet get, RzConfigBindSet set, RzConfigBindOpts opts = nullptr)
			: ConfigBase(var, desc), get(get), set(set), opts(opts) {}

		const char* Get(RzConfig *cfg) const		{ return bind_value.c_str(); };
		void Set(RzConfig *cfg, const char* value)	{
			if (set(NULL, value)) {
				bind_value = value;
			}
		};
		void Add(RzConfig *cfg)						{
			rz_config_add_string_bind(cfg, name.c_str(), desc.c_str(), get, set, opts, static_cast<void *>(this));
		};
};

static std::recursive_mutex decompiler_mutex;
static int lib_init_refcount = 0; // protected by decompiler_mutex, refcounts rz_ghidra_lib_init initialization

static bool SleighHomeConfigSet(void */* user */, const void *pvalue) {
	std::lock_guard<std::recursive_mutex> lock(decompiler_mutex);
	auto value = reinterpret_cast<const char *>(pvalue);
	SleighArchitecture::shutdown();
	SleighArchitecture::specpaths = FileManage();
	if(value && *value)
		SleighArchitecture::scanForSleighDirectories(value);
	return true;
}

static bool SleighHomeConfigGet(void *user, void *pvalue) {
	auto cfgbind = reinterpret_cast<ConfigBind *>(user);
	auto value = reinterpret_cast<const char **>(pvalue);
	*value = cfgbind->Get(NULL);
	return true;
}

static ConfigBind cfg_var_sleighhome      ("sleighhome",            "SLEIGHHOME", SleighHomeConfigGet, SleighHomeConfigSet);
static ConfigStr  cfg_var_sleighid        ("lang",         "",       "Custom Sleigh ID to override auto-detection (e.g. x86:LE:32:default)");
static ConfigBool cfg_var_cmt_cpp         ("cmt.cpp",      true,     "C++ comment style");
static ConfigInt  cfg_var_cmt_indent      ("cmt.indent",   4,        "Comment indent");
static ConfigBool cfg_var_nl_brace_fcn    ("nl.brace.fcn", true,     "Newline before opening '{' after function prototype");
static ConfigBool cfg_var_nl_brace_ifelse ("nl.brace.ifelse", false, "Newline before opening '{' in if/else");
static ConfigBool cfg_var_nl_brace_loop   ("nl.brace.loop", false,   "Newline before opening '{' in loop");
static ConfigBool cfg_var_nl_brace_switch ("nl.brace.switch", false, "Newline before opening '{' in switch");
static ConfigBool cfg_var_nl_else         ("nl.else",      false,    "Newline before else");
static ConfigInt  cfg_var_indent          ("indent",       4,        "Indent increment");
static ConfigInt  cfg_var_linelen         ("linelen",      120,      "Max line length");
static ConfigInt  cfg_var_maximplref      ("maximplref",   2,        "Maximum number of references to an expression before showing an explicit variable.");
static ConfigBool cfg_var_rawptr          ("rawptr",       true,     "Show unknown globals as raw addresses instead of variables");
static ConfigBool cfg_var_ropropagate     ("ropropagate",  true,     "Propagate read-only memory locations as constants");
static ConfigBool cfg_var_verbose         ("verbose",      true,     "Show verbose warning messages while decompiling");
static ConfigInt  cfg_var_max_bbs         ("max_bbs",      0,        "Maximum number of basic blocks allowed for decompilation (0 = unlimited)");
static ConfigInt  cfg_var_json_schema     ("json.schema",  0,        "JSON output schema version for pdgj (0 = legacy, 1 = versioned with function metadata and line offsets)");
static ConfigBool cfg_var_deobf           ("deobf",        false,    "Enable experimental P-code deobfuscation passes (MBA, opaque, CFG hints)");
static ConfigBool cfg_var_deobf_mba       ("deobf.mba",    true,     "Enable algebraic MBA simplification rules when ghidra.deobf=true");
static ConfigBool cfg_var_deobf_opaque    ("deobf.opaque", true,     "Enable opaque predicate branch pruning when ghidra.deobf=true");
static ConfigBool cfg_var_deobf_deflatten ("deobf.deflatten", true,  "Enable control-flow flattening (CFF) recovery when ghidra.deobf=true");
static ConfigBool cfg_var_deobf_z3        ("deobf.z3",        false, "Enable optional Z3 equivalence-verified MBA synthesis when ghidra.deobf=true");
static ConfigBool cfg_var_deobf_jumptable ("deobf.jumptable", true,  "Forward Rizin jump-table hints to Ghidra when ghidra.deobf=true");

class DecompilerLock
{
	public:
		DecompilerLock(RzCore *core)
		{
			if(!decompiler_mutex.try_lock())
			{
				void *bed = rz_interrupt_sleep_begin(core->intr);
				decompiler_mutex.lock();
				rz_interrupt_sleep_end(core->intr, bed);
			}
		}

		~DecompilerLock()
		{
			decompiler_mutex.unlock();
		}
};

class InterruptBreakGuard
{
	private:
		RzInterrupt *intr;
	public:
		explicit InterruptBreakGuard(RzCore *core) : intr(core ? core->intr : nullptr)
		{
			if(intr)
				rz_interrupt_break_push(intr, nullptr, nullptr);
		}
		~InterruptBreakGuard()
		{
			if(intr)
				rz_interrupt_break_pop(intr);
		}
};

enum class DecompileMode { DEFAULT, XML, DEBUG_XML, OFFSET, STATEMENTS, JSON };

//#define DEBUG_EXCEPTIONS

static void ApplyPrintCConfig(RzConfig *cfg, PrintC *print_c)
{
	if(!print_c)
		return;

	if(cfg_var_cmt_cpp.Get(cfg))
		print_c->setCPlusPlusStyleComments();
	else
		print_c->setCStyleComments();

	if(auto *rizin_print_c = dynamic_cast<RizinPrintC *>(print_c))
		rizin_print_c->setSpaceAfterComma(true);

	print_c->setBraceFormatFunction(cfg_var_nl_brace_fcn.Get(cfg) ? Emit::next_line : Emit::same_line);
	print_c->setBraceFormatIfElse(cfg_var_nl_brace_ifelse.Get(cfg) ? Emit::next_line : Emit::same_line);
	print_c->setBraceFormatLoop(cfg_var_nl_brace_loop.Get(cfg) ? Emit::next_line : Emit::same_line);
	print_c->setBraceFormatSwitch(cfg_var_nl_brace_switch.Get(cfg) ? Emit::next_line : Emit::same_line);
	print_c->setNewlineBeforeElse(cfg_var_nl_else.Get(cfg));
	print_c->setIndentIncrement(cfg_var_indent.Get(cfg));
	print_c->setLineCommentIndent(cfg_var_cmt_indent.Get(cfg));
	print_c->setMaxLineSize(cfg_var_linelen.Get(cfg));
}

static void Decompile(RzCore *core, ut64 addr, DecompileMode mode, std::stringstream &out_stream, RzAnnotatedCode **out_code)
{
	RzAnalysisFunction *function = rz_analysis_get_fcn_in(core->analysis, addr, RZ_ANALYSIS_FCN_TYPE_NULL);
	if(!function)
		throw LowlevelError("No function at this offset");
	const ut64 max_bbs = cfg_var_max_bbs.Get(core->config);
	const size_t bb_count = function->bbs ? rz_pvector_len(function->bbs) : 0;
	if(max_bbs > 0 && bb_count > max_bbs)
		throw LowlevelError("Function exceeds ghidra.max_bbs limit (" + std::to_string(bb_count) + " > " + std::to_string(max_bbs) + ")");
	InterruptBreakGuard break_guard(core);
	if(core->intr && rz_interrupt_is_breaked(core->intr))
		throw LowlevelError("Decompilation interrupted");
	RizinArchitecture arch(core, cfg_var_sleighid.Get(core->config));
	DocumentStorage store;
	arch.max_implied_ref = cfg_var_maximplref.Get(core->config);
	arch.readonlypropagate = cfg_var_ropropagate.Get(core->config);
	arch.setRawPtr(cfg_var_rawptr.Get(core->config));
	arch.setTargetFunctionAddr(function->addr);
	rz_ghidra_deobf::DeobfOptions deobf_opts;
	deobf_opts.enabled = cfg_var_deobf.Get(core->config);
	deobf_opts.mba = cfg_var_deobf_mba.Get(core->config);
	deobf_opts.opaque = cfg_var_deobf_opaque.Get(core->config);
	deobf_opts.deflatten = cfg_var_deobf_deflatten.Get(core->config);
	deobf_opts.z3 = cfg_var_deobf_z3.Get(core->config);
	deobf_opts.jumptable = cfg_var_deobf_jumptable.Get(core->config);
	arch.setDeobfOptions(deobf_opts);
	arch.init(store);
	Funcdata *func = arch.symboltab->getGlobalScope()->findFunction(Address(arch.getDefaultCodeSpace(), function->addr));
	arch.print->setOutputStream(&out_stream);
	arch.setPrintLanguage("rizin-c-language");
	ApplyPrintCConfig(core->config, dynamic_cast<PrintC *>(arch.print));
	if(!func)
		throw LowlevelError("No function in Scope");

	// Other archs are not tested
	if (strcmp(rz_analysis_get_arch_target(core->analysis)->arch, "x86") == 0)
		// Must be called after arch.init(), but before decompiling the function
		PcodeFixupPreprocessor::fixupSharedReturnJumpToRelocs(function, func, core, arch);

	RizinJumpTableHints rz_jts;
	ut64 entry_jt_va = UT64_MAX;
	if (deobf_opts.enabled) {
		PcodeFixupPreprocessor::applyRizinCfgHints(function, func, core, arch);
		if (deobf_opts.jumptable) {
			PcodeFixupPreprocessor::collectRizinJumpTableHints(function, func, core, arch, rz_jts);
			entry_jt_va = PcodeFixupPreprocessor::findEntryBlockJumpTable(function, func, core, arch, rz_jts);
		}
	}

	arch.getCore()->sleepBegin();
	auto action = arch.allacts.getCurrent();
	int res = 0;
#ifndef DEBUG_EXCEPTIONS
	try
	{
#endif
		struct ActionBreakPointGuard {
			Action *act;
			explicit ActionBreakPointGuard(Action *a) : act(a) {}
			~ActionBreakPointGuard() {
				if (act)
					act->clearBreakPoints();
			}
		};

		std::unordered_set<ut64> installed_jts;
		std::unordered_set<ut64> poisoned_jts;
		if (deobf_opts.enabled && deobf_opts.jumptable) {
			constexpr int kMaxJumpTableWaves = 16;
			constexpr int kMaxJumpTableRestarts = 32;
			std::unordered_set<ut64> checked_non_jt_vas;
			int restarts_used = 0;

			auto resetForRestart = [&]() {
				arch.clearAnalysis(func);
				arch.clearWarnings();
			};

			auto tryBatch = [&](const std::vector<ut64> &batch, size_t lo, size_t hi, bool &accepted_any) -> bool {
				++restarts_used;
				resetForRestart();
				for (size_t idx = lo; idx < hi; ++idx) {
					ut64 va = batch[idx];
					auto jtit = rz_jts.find(va);
					if (jtit != rz_jts.end()) {
						PcodeFixupPreprocessor::installRizinJumpTableOverride(func, arch, va, jtit->second);
						installed_jts.insert(va);
					}
				}
				bool ok = true;
				try {
					action->reset(*func);
					res = action->perform(*func);
				} catch (const LowlevelError &) {
					ok = false;
				}
				if (ok) {
					PcodeFixupPreprocessor::pruneUnreachedJumpTableOverrides(func, installed_jts, poisoned_jts);
					for (size_t idx = lo; idx < hi; ++idx) {
						if (installed_jts.count(batch[idx])) {
							accepted_any = true;
							break;
						}
					}
					return true;
				}
				resetForRestart();
				for (size_t idx = lo; idx < hi; ++idx) {
					ut64 va = batch[idx];
					PcodeFixupPreprocessor::removeRizinJumpTableOverride(func, arch, va);
					installed_jts.erase(va);
				}
				return false;
			};

			auto bisectBatch = [&](auto &&self, const std::vector<ut64> &batch, size_t lo, size_t hi,
				bool &func_at_valid_state, bool &accepted_any) -> void {
				if (lo >= hi || restarts_used >= kMaxJumpTableRestarts)
					return;
				if (tryBatch(batch, lo, hi, accepted_any)) {
					func_at_valid_state = true;
					return;
				}
				func_at_valid_state = false;
				const size_t n = hi - lo;
				if (n == 1) {
					poisoned_jts.insert(batch[lo]);
					return;
				}
				const size_t mid = lo + n / 2;
				self(self, batch, lo, mid, func_at_valid_state, accepted_any);
				self(self, batch, mid, hi, func_at_valid_state, accepted_any);
			};

			ActionBreakPointGuard jt_bp_guard(action);
			action->setBreakPoint(Action::break_start, "fullloop");

			// Wave 0: run native ActionStart with ZERO speculative jump-table overrides.
			try {
				action->reset(*func);
				res = action->perform(*func);
			} catch (const LowlevelError &wave0_err) {
				// Only if native ActionStart fails before reaching fullloop, retry with
				// the strictly single entry-block indirect jump override if present.
				if (entry_jt_va == UT64_MAX || rz_jts.find(entry_jt_va) == rz_jts.end() ||
					poisoned_jts.count(entry_jt_va)) {
					throw;
				}
				resetForRestart();
				++restarts_used;
				PcodeFixupPreprocessor::installRizinJumpTableOverride(func, arch, entry_jt_va, rz_jts[entry_jt_va]);
				installed_jts.insert(entry_jt_va);
				try {
					action->reset(*func);
					res = action->perform(*func);
				} catch (const LowlevelError &) {
					resetForRestart();
					PcodeFixupPreprocessor::removeRizinJumpTableOverride(func, arch, entry_jt_va);
					installed_jts.erase(entry_jt_va);
					poisoned_jts.insert(entry_jt_va);
					throw wave0_err;
				}
				PcodeFixupPreprocessor::pruneUnreachedJumpTableOverrides(func, installed_jts, poisoned_jts);
			}

			for (int wave = 0; wave < kMaxJumpTableWaves && res < 0 && restarts_used < kMaxJumpTableRestarts; ++wave) {
				std::vector<ut64> pending;
				PcodeFixupPreprocessor::findReachedRizinJumpTables(
					func, arch, rz_jts, installed_jts, poisoned_jts, checked_non_jt_vas, pending);
				if (pending.empty())
					break;
				bool func_at_valid_state = false;
				bool accepted_any = false;
				bisectBatch(bisectBatch, pending, 0, pending.size(), func_at_valid_state, accepted_any);
				if (!func_at_valid_state) {
					action->reset(*func);
					res = action->perform(*func);
					PcodeFixupPreprocessor::pruneUnreachedJumpTableOverrides(func, installed_jts, poisoned_jts);
				}
				if (!accepted_any)
					break;
			}
			PcodeFixupPreprocessor::pruneUnreachedJumpTableOverrides(func, installed_jts, poisoned_jts);
			action->clearBreakPoints();
			if (res < 0)
				res = action->perform(*func);
		} else {
			action->reset(*func);
			res = action->perform(*func);
		}
		if (deobf_opts.enabled && deobf_opts.deflatten && res >= 0) {
			rz_ghidra_deobf::DeflattenPlan plan = rz_ghidra_deobf::analyzeDeflattenPlan(*func);
			if (!plan.empty()) {
				arch.clearAnalysis(func);
				arch.clearWarnings();
				if (deobf_opts.jumptable) {
					for (ut64 va : installed_jts) {
						if (poisoned_jts.count(va))
							continue;
						auto jtit = rz_jts.find(va);
						if (jtit != rz_jts.end())
							PcodeFixupPreprocessor::installRizinJumpTableOverride(func, arch, va, jtit->second);
					}
				}
				action->reset(*func);
				ActionBreakPointGuard bp_guard(action);
				action->setBreakPoint(Action::break_start, "fullloop");
				for (int attempt = 0; attempt < 4; ++attempt) {
					res = action->perform(*func);
					if (res >= 0)
						break;
					if (deobf_opts.jumptable)
						PcodeFixupPreprocessor::pruneUnreachedJumpTableOverrides(func, installed_jts, poisoned_jts);
					if (!rz_ghidra_deobf::applyDeflattenPlan(*func, plan)) {
						// Fail-closed: stop intercepting restarts and complete normal decompilation.
						action->clearBreakPoints();
						res = action->perform(*func);
						break;
					}
				}
				action->clearBreakPoints();
				if (res < 0)
					res = action->perform(*func);
			}
		}
#ifndef DEBUG_EXCEPTIONS
	}
	catch(...)
	{
		action->clearBreakPoints();
		arch.getCore()->sleepEndForce();
		arch.clearAnalysis(func);
		throw;
	}
#endif
	arch.getCore()->sleepEnd();
	if (res<0)
		eprintf("break\n");
	/*else
	{
		eprintf("Decompilation complete\n");
		if(res==0)
			eprintf("(no change)\n");
	}*/
	if(cfg_var_verbose.Get(core->config))
	{
		for(const auto &warning : arch.getWarnings())
			func->warningHeader("[rz-ghidra] " + warning);
	}
	switch (mode)
	{
		case DecompileMode::XML:
		case DecompileMode::DEFAULT:
		case DecompileMode::JSON:
		case DecompileMode::OFFSET:
		case DecompileMode::STATEMENTS:
			arch.print->setMarkup(true);
			arch.print->setPackedOutput(false);
			break;
		default:
			break;
	}
	if(mode == DecompileMode::XML)
	{
		out_stream << "<result><function>";
		XmlEncode enc(out_stream);
		func->encode(enc, 0, true, false);
		out_stream << "</function><code>";
	}
	switch(mode)
	{
		case DecompileMode::XML:
		case DecompileMode::DEFAULT:
		case DecompileMode::JSON:
		case DecompileMode::OFFSET:
		case DecompileMode::STATEMENTS:
			arch.print->docFunction(func);
			if(mode != DecompileMode::XML)
			{
				*out_code = ParseCodeXML(func, out_stream.str().c_str());
				if (!*out_code)
					throw LowlevelError("Failed to parse XML code from Decompiler");
			}
			break;
		case DecompileMode::DEBUG_XML: {
			XmlEncode enc(out_stream);
			arch.encode(enc);
			break;
		}
		default:
			break;
	}
}

RZ_API RzAnnotatedCode *rz_ghidra_decompile_annotated_code(RzCore *core, ut64 addr)
{
	DecompilerLock lock(core);
	RzAnnotatedCode *code = nullptr;
#ifndef DEBUG_EXCEPTIONS
	try
	{
#endif
		std::stringstream out_stream;
		Decompile(core, addr, DecompileMode::DEFAULT, out_stream, &code);
		return code;
#ifndef DEBUG_EXCEPTIONS
	}
	catch(const LowlevelError &error)
	{
		std::string s = "Ghidra Decompiler Error: " + error.explain;
		char *err = strdup (s.c_str());
 		code = rz_annotated_code_new(err);
		// Push an annotation with: range = full string, type = error
		// For this, we have to modify RzAnnotatedCode to have one more type; for errors
		return code;
	}
#endif
}

static void PrintDecompiledJsonV1(RzCore *core, RzAnnotatedCode *code)
{
	PJ *pj = pj_new();
	if(!pj)
		return;
	pj_o(pj);
	pj_ki(pj, "schema_version", 1);

	RzAnalysisFunction *fcn = rz_analysis_get_fcn_in(core->analysis, core->offset, RZ_ANALYSIS_FCN_TYPE_NULL);
	if(fcn)
	{
		pj_ko(pj, "function");
		pj_ks(pj, "name", fcn->name ? fcn->name : "");
		pj_kn(pj, "addr", fcn->addr);
		pj_kn(pj, "size", rz_analysis_function_realsize(fcn));
		pj_kn(pj, "bb_count", fcn->bbs ? (ut64)rz_pvector_len(fcn->bbs) : 0);
		pj_end(pj);
	}

	pj_ks(pj, "code", code->code ? code->code : "");

	// Stable 1-based line-to-address mapping
	RzVector *line_offsets = rz_annotated_code_line_offsets(code);
	pj_ka(pj, "lines");
	const char *text = code->code ? code->code : "";
	const char *line_start = text;
	size_t line_idx = 0;
	while(*line_start)
	{
		const char *nl = strchr(line_start, '\n');
		size_t line_len = nl ? (size_t)(nl - line_start) : strlen(line_start);
		pj_o(pj);
		pj_kn(pj, "line", (ut64)(line_idx + 1));
		if(line_offsets && line_idx < line_offsets->len)
		{
			ut64 off = *(ut64 *)rz_vector_index_ptr(line_offsets, line_idx);
			if(off != UT64_MAX)
				pj_kn(pj, "offset", off);
			else
				pj_knull(pj, "offset");
		}
		else
		{
			pj_knull(pj, "offset");
		}
		std::string line_str(line_start, line_len);
		pj_ks(pj, "text", line_str.c_str());
		pj_end(pj);
		line_idx++;
		if(!nl)
			break;
		line_start = nl + 1;
	}
	pj_end(pj);
	rz_vector_free(line_offsets);

	pj_ka(pj, "annotations");
	for(size_t i = 0; i < code->annotations.len; i++)
	{
		const auto *annotation = reinterpret_cast<const RzCodeAnnotation *>(rz_vector_index_ptr(&code->annotations, i));
		pj_o(pj);
		pj_kn(pj, "start", (ut64)annotation->start);
		pj_kn(pj, "end", (ut64)annotation->end);
		switch(annotation->type)
		{
			case RZ_CODE_ANNOTATION_TYPE_OFFSET:
				pj_ks(pj, "type", "offset");
				pj_kn(pj, "offset", annotation->offset.offset);
				break;
			case RZ_CODE_ANNOTATION_TYPE_FUNCTION_NAME:
				pj_ks(pj, "type", "function_name");
				pj_ks(pj, "name", annotation->reference.name ? annotation->reference.name : "");
				pj_kn(pj, "offset", annotation->reference.offset);
				break;
			case RZ_CODE_ANNOTATION_TYPE_GLOBAL_VARIABLE:
				pj_ks(pj, "type", "global_variable");
				pj_kn(pj, "offset", annotation->reference.offset);
				break;
			case RZ_CODE_ANNOTATION_TYPE_CONSTANT_VARIABLE:
				pj_ks(pj, "type", "constant_variable");
				pj_kn(pj, "offset", annotation->reference.offset);
				break;
			case RZ_CODE_ANNOTATION_TYPE_LOCAL_VARIABLE:
				pj_ks(pj, "type", "local_variable");
				pj_ks(pj, "name", annotation->variable.name ? annotation->variable.name : "");
				break;
			case RZ_CODE_ANNOTATION_TYPE_FUNCTION_PARAMETER:
				pj_ks(pj, "type", "function_parameter");
				pj_ks(pj, "name", annotation->variable.name ? annotation->variable.name : "");
				break;
			case RZ_CODE_ANNOTATION_TYPE_SYNTAX_HIGHLIGHT: {
				pj_ks(pj, "type", "syntax_highlight");
				const char *type_str = nullptr;
				switch(annotation->syntax_highlight.type)
				{
					case RZ_SYNTAX_HIGHLIGHT_TYPE_KEYWORD: type_str = "keyword"; break;
					case RZ_SYNTAX_HIGHLIGHT_TYPE_COMMENT: type_str = "comment"; break;
					case RZ_SYNTAX_HIGHLIGHT_TYPE_DATATYPE: type_str = "datatype"; break;
					case RZ_SYNTAX_HIGHLIGHT_TYPE_FUNCTION_NAME: type_str = "function_name"; break;
					case RZ_SYNTAX_HIGHLIGHT_TYPE_FUNCTION_PARAMETER: type_str = "function_parameter"; break;
					case RZ_SYNTAX_HIGHLIGHT_TYPE_LOCAL_VARIABLE: type_str = "local_variable"; break;
					case RZ_SYNTAX_HIGHLIGHT_TYPE_CONSTANT_VARIABLE: type_str = "constant_variable"; break;
					case RZ_SYNTAX_HIGHLIGHT_TYPE_GLOBAL_VARIABLE: type_str = "global_variable"; break;
				}
				if(type_str)
					pj_ks(pj, "syntax_highlight", type_str);
				break;
			}
		}
		pj_end(pj);
	}
	pj_end(pj);

	pj_end(pj);
	rz_cons_printf(core->cons, "%s\n", pj_string(pj));
	pj_free(pj);
}

static RzCmdStatus DecompileCmd(RzCore *core, DecompileMode mode)
{
	DecompilerLock lock(core);

#ifndef DEBUG_EXCEPTIONS
	try
	{
#endif
		RzAnnotatedCode *code = nullptr;
		std::stringstream out_stream;
		Decompile(core, core->offset, mode, out_stream, &code);
		switch(mode)
		{
			case DecompileMode::OFFSET:
			{
				RzVector *offsets = rz_annotated_code_line_offsets(code);
				rz_core_annotated_code_print(code, offsets, core->cons);
				rz_vector_free(offsets);
			}
			break;
			case DecompileMode::DEFAULT:
				rz_core_annotated_code_print(code, nullptr, core->cons);
				break;
			case DecompileMode::STATEMENTS:
				rz_core_annotated_code_print_comment_cmds(code, core->cons);
				break;
			case DecompileMode::JSON:
				if(cfg_var_json_schema.Get(core->config) >= 1)
					PrintDecompiledJsonV1(core, code);
				else
					rz_core_annotated_code_print_json(code, core->cons);
				break;
			case DecompileMode::XML:
				out_stream << "</code></result>";
				// fallthrough
			default:
				rz_cons_printf(core->cons, "%s\n", out_stream.str().c_str());
				break;
		}
		rz_annotated_code_free(code);
		return RZ_CMD_STATUS_OK;
#ifndef DEBUG_EXCEPTIONS
	}
	catch(const LowlevelError &error)
	{
		const bool interrupted = error.explain == "Decompilation interrupted";
		std::string s = "Ghidra Decompiler Error: " + error.explain;
		if(mode == DecompileMode::JSON)
		{
			PJ *pj = pj_new ();
			if(!pj)
				return RZ_CMD_STATUS_ERROR;
			pj_o(pj);
			if(cfg_var_json_schema.Get(core->config) >= 1)
			{
				pj_ki(pj, "schema_version", 1);
				pj_kb(pj, "guardrail", error.explain.find("ghidra.max_bbs") != std::string::npos);
				pj_kb(pj, "interrupted", interrupted);
			}
			pj_k(pj, "errors");
			pj_a(pj);
			pj_s(pj, s.c_str());
			pj_end(pj);
			pj_end(pj);
			rz_cons_printf(core->cons, "%s\n", pj_string (pj));
			pj_free(pj);
		}
		else if(!interrupted)
		{
			eprintf("%s\n", s.c_str());
		}
		if(interrupted)
		{
			RZ_LOG_ERROR("%s\n", s.c_str());
			return RZ_CMD_STATUS_ERROR;
		}
		return RZ_CMD_STATUS_OK;
	}
#endif
}


// see sleighexample.cc
class AssemblyRaw : public AssemblyEmit
{
	private:
		RzCore *_core = nullptr;

	public:
		AssemblyRaw(RzCore *core) : _core(core) {}

		void dump(const Address &addr, const string &mnem, const string &body) override
		{
			std::stringstream ss;
			addr.printRaw(ss);
			ss << ": " << mnem << ' ' << body;
			rz_cons_printf(_core->cons, "%s\n", ss.str().c_str());
		}
};

class PcodeRawOut : public PcodeEmit
{
	private:
		const Translate *trans = nullptr;
		RzCore *_core = nullptr;

		void print_vardata(ostream &s, VarnodeData &data)
		{
			AddrSpace *space = data.space;
			if(space->getName() == "register" || space->getName() == "mem")
			    s << space->getTrans()->getRegisterName(data.space, data.offset, data.size);
		    else if(space->getName() == "ram")
		    {
			    if(data.size == 1)
				    s << "byte_ptr(";
			    if(data.size == 2)
				    s << "word_ptr(";
			    if(data.size == 4)
				    s << "dword_ptr(";
			    if(data.size == 8)
				    s << "qword_ptr(";
			    space->printRaw(s, data.offset);
			    s << ')';
		    }
		    else if(space->getName() == "const")
			    static_cast<ConstantSpace *>(space)->printRaw(s, data.offset);
		    else if(space->getName() == "unique")
		    {
			    s << '(' << data.space->getName() << ',';
			    data.space->printOffset(s, data.offset);
			    s << ',' << dec << data.size << ')';
		    }
		    else if(space->getName() == "DATA")
			{
				s << '(' << data.space->getName() << ',';
				data.space->printOffset(s,data.offset);
				s << ',' << dec << data.size << ')';
			}
			else
			{
			    s << '(' << data.space->getName() << ',';
			    data.space->printOffset(s, data.offset);
			    s << ',' << dec << data.size << ')';
		    }
	    }

	public:
	    PcodeRawOut(const Translate *t, RzCore *core): trans(t), _core(core) {}

	    void dump(const Address &addr, OpCode opc, VarnodeData *outvar, VarnodeData *vars,
	              int4 isize) override
	    {
		    std::stringstream ss;
		    if(opc == CPUI_STORE && isize == 3)
		    {
			    print_vardata(ss, vars[2]);
			    ss << " = ";
			    isize = 2;
		    }
		    if(outvar)
		    {
			    print_vardata(ss,*outvar);
				ss << " = ";
		    }
		    ss << get_opname(opc);
			// Possibly check for a code reference or a space reference
			ss << ' ';
			// For indirect case in SleighBuilder::dump(OpTpl *op)'s "vn->isDynamic(*walker)" branch.
			if (isize > 1 && vars[0].size == sizeof(AddrSpace *) && vars[0].space->getName() == "const"
				&& (vars[0].offset >> 24) == ((uintb)vars[1].space >> 24) && trans == ((AddrSpace*)vars[0].offset)->getTrans())
			{
				ss << ((AddrSpace*)vars[0].offset)->getName();
			    ss << '[';
			    print_vardata(ss, vars[1]);
			    ss << ']';
			    for(int4 i = 2; i < isize; ++i)
			    {
				    ss << ", ";
				    print_vardata(ss, vars[i]);
			    }
		    }
		    else
		    {
			    print_vardata(ss, vars[0]);
			    for(int4 i = 1; i < isize; ++i)
			    {
				    ss << ", ";
					print_vardata(ss, vars[i]);
			    }
		    }
			rz_cons_printf(_core->cons, "    %s\n", ss.str().c_str());
	    }
};

static void Disassemble(RzCore *core, ut64 ops)
{
	if(!ops)
		ops = 10; // random default value

	RizinArchitecture arch(core, cfg_var_sleighid.Get(core->config));
	DocumentStorage store;
	arch.init(store);

	const Translate *trans = arch.translate;
	PcodeRawOut emit(arch.translate, core);
	AssemblyRaw assememit(core);
	Address addr(trans->getDefaultCodeSpace(), core->offset);
	for(ut64 i=0; i<ops; i++)
	{
		try
		{
			trans->printAssembly(assememit, addr);
			auto length = trans->oneInstruction(emit, addr);
			addr = addr + length;
		}
		catch(const BadDataError &error)
		{
			std::stringstream ss;
			addr.printRaw(ss);
			rz_cons_printf(core->cons, "%s: invalid\n", ss.str().c_str());
			addr = addr + trans->getAlignment();
		}
	}
}

static void ListSleighLangs(RzCore *core)
{
	DecompilerLock lock(core);

	RizinArchitecture::collectSpecFiles(std::cerr);
	auto langs = SleighArchitecture::getDescriptions();
	if(langs.empty())
	{
		rz_cons_printf(core->cons, "No languages available, make sure %s is set correctly!\n", cfg_var_sleighhome.GetName());
		return;
	}

	std::vector<std::string> ids;
	std::transform(langs.begin(), langs.end(), std::back_inserter(ids), [](const LanguageDescription &lang) { return lang.getId(); });
	std::sort(ids.begin(), ids.end());
	std::for_each(ids.begin(), ids.end(), [&](const std::string &id) {
		rz_cons_printf(core->cons, "%s\n", id.c_str());
	});
}

static void PrintAutoSleighLang(RzCore *core)
{
	DecompilerLock lock(core);
	try
	{
		auto id = SleighIdFromCore(core);
		rz_cons_printf(core->cons, "%s\n", id.c_str());
	}
	catch(LowlevelError &e)
	{
		eprintf("%s\n", e.explain.c_str());
	}
}

static void EnablePlugin(RzCore *core)
{
	auto id = SleighIdFromCore(core);
	rz_config_set(core->config, "ghidra.lang", id.c_str());
	rz_config_set(core->config, "asm.arch", "ghidra");
	rz_config_set(core->config, "asm.cpu", id.c_str());
}

static void SetInitialSleighHome(RzConfig *cfg)
{
	// user-set, for example from .rizinrc
	std::string user_set = cfg_var_sleighhome.Get(cfg);
	if(!user_set.empty())
		return;

	// SLEIGHHOME env
	const char *sleighhomepath = getenv("SLEIGHHOME");
	if(sleighhomepath && *sleighhomepath)
	{
		cfg_var_sleighhome.Set(cfg, sleighhomepath);
		return;
	}

#ifdef RZ_GHIDRA_SLEIGHHOME_DEFAULT
	if(rz_file_is_directory(RZ_GHIDRA_SLEIGHHOME_DEFAULT))
	{
		cfg_var_sleighhome.Set(cfg, RZ_GHIDRA_SLEIGHHOME_DEFAULT);
		return;
	}
#endif

	// rz-pm-installed ghidra
	char *homepath = rz_str_home(".local/share/rizin/rz-pm/git/ghidra");
	if(homepath && rz_file_is_directory(homepath))
	{
		cfg_var_sleighhome.Set(cfg, homepath);
	}
	rz_mem_free (homepath);
}

#define with(T, ...) ([]{ T ${}; __VA_ARGS__; return $; }())

static const RzCmdDescArg args_none[] = {{}};

static RzCmdDescDetailEntry root_details_env[] = {
	with(RzCmdDescDetailEntry,
		$.text = "$SLEIGHHOME";
		$.comment = "Path to ghidra build root directory"
	),
	{}
};

static RzCmdDescDetail root_details[] = {
	with(RzCmdDescDetail,
		$.name = "Environment",
		$.entries = root_details_env
	),
	{}
};

static const RzCmdDescHelp root_help = with(RzCmdDescHelp,
	$.summary = "Native Ghidra decompiler and Sleigh Disassembler plugin";
	$.args = args_none;
	$.details = root_details
);

static const RzCmdDescHelp pdg_help = with(RzCmdDescHelp,
	$.summary = "Decompile current function with the Ghidra decompiler";
	$.args = args_none
);

static RzCmdStatus pdg_handler(RzCore *core, int argc, const char **argv) {
	return DecompileCmd(core, DecompileMode::DEFAULT);
}

static const RzCmdDescHelp pdgd_help = with(RzCmdDescHelp,
	$.summary = "Dump the debug XML Dump";
	$.args = args_none
);

static RzCmdStatus pdgd_handler(RzCore *core, int argc, const char **argv) {
	return DecompileCmd(core, DecompileMode::DEBUG_XML);
}

static const RzCmdDescHelp pdgx_help = with(RzCmdDescHelp,
	$.summary = "Dump the XML of the current decompiled function";
	$.args = args_none
);

static RzCmdStatus pdgx_handler(RzCore *core, int argc, const char **argv) {
	return DecompileCmd(core, DecompileMode::XML);
}

static const RzCmdDescHelp pdgj_help = with(RzCmdDescHelp,
	$.summary = "Dump the current decompiled function as JSON";
	$.args = args_none
);

static RzCmdStatus pdgj_handler(RzCore *core, int argc, const char **argv) {
	return DecompileCmd(core, DecompileMode::JSON);
}

static const RzCmdDescHelp pdgo_help = with(RzCmdDescHelp,
	$.summary = "Decompile current function side by side with offsets";
	$.args = args_none
);

static RzCmdStatus pdgo_handler(RzCore *core, int argc, const char **argv) {
	return DecompileCmd(core, DecompileMode::OFFSET);
}

static const RzCmdDescHelp pdgs_help = with(RzCmdDescHelp,
	$.summary = "Display loaded Sleigh Languages";
	$.args = args_none
);

static RzCmdStatus pdgs_handler(RzCore *core, int argc, const char **argv) {
	ListSleighLangs(core);
	return RZ_CMD_STATUS_OK;
}

static const RzCmdDescHelp pdgss_help = with(RzCmdDescHelp,
	$.summary = "Display automatically matched Sleigh Language ID";
	$.args = args_none
);

static RzCmdStatus pdgss_handler(RzCore *core, int argc, const char **argv) {
	PrintAutoSleighLang(core);
	return RZ_CMD_STATUS_OK;
}

static const RzCmdDescArg pdgsd_args[] = {
	with(RzCmdDescArg,
		$.name = "N";
		$.optional = true;
		$.type = RZ_CMD_ARG_TYPE_NUM;
	),
	{},
};

static const RzCmdDescHelp pdgsd_help = with(RzCmdDescHelp,
	$.summary = "Disassemble N instructions with Sleigh and print pcode";
	$.args = pdgsd_args;
);

static RzCmdStatus pdgsd_handler(RzCore *core, int argc, const char **argv) {
	ut64 ops = argc > 1 ? (ut64)strtoull(argv[1], nullptr, 0) : 0;
	Disassemble(core, ops);
	return RZ_CMD_STATUS_OK;
}

static const RzCmdDescHelp pdga_help = with(RzCmdDescHelp,
	$.summary = "Switch to RzAsm and RzAnalysis plugins driven by SLEIGH from Ghidra";
	$.args = args_none
);

static RzCmdStatus pdga_handler(RzCore *core, int argc, const char **argv) {
	EnablePlugin(core);
	return RZ_CMD_STATUS_OK;
}

static const RzCmdDescHelp pdgstar_help = with(RzCmdDescHelp,
	$.summary = "Decompiled code is returned to rizin as comment";
	$.args = args_none
);

static RzCmdStatus pdgstar_handler(RzCore *core, int argc, const char **argv) {
	return DecompileCmd(core, DecompileMode::STATEMENTS);
}

void rz_ghidra_lib_init(void)
{
	std::lock_guard<std::recursive_mutex> lock(decompiler_mutex);
	lib_init_refcount++;
	startDecompilerLibrary(nullptr);
}

void rz_ghidra_lib_fini(void)
{
	std::lock_guard<std::recursive_mutex> lock(decompiler_mutex);
	lib_init_refcount--;
	if(lib_init_refcount < 0)
		return;
	if(lib_init_refcount == 0)
		shutdownDecompilerLibrary();
}

struct PluginContext
{
	RzCmdDesc *root_cd;
};

static bool rz_ghidra_init(RzCore *core, void **user)
{
	std::lock_guard<std::recursive_mutex> lock(decompiler_mutex);
	rz_ghidra_lib_init();

	RzConfig *cfg = core->config;
	for(auto var : ConfigBase::GetAll())
	{
		var->Add(cfg);
	}

	auto rzcmd = core->rcmd;
	RzCmdDesc *root_cd = rz_cmd_desc_group_new(rzcmd, rz_cmd_get_desc(rzcmd, "pd"), "pdg", pdg_handler, &pdg_help, &root_help);
	rz_cmd_desc_argv_new(rzcmd, root_cd, "pdgd", pdgd_handler, &pdgd_help);
	rz_cmd_desc_argv_new(rzcmd, root_cd, "pdgx", pdgx_handler, &pdgx_help);
	rz_cmd_desc_argv_new(rzcmd, root_cd, "pdgj", pdgj_handler, &pdgj_help);
	rz_cmd_desc_argv_new(rzcmd, root_cd, "pdgo", pdgo_handler, &pdgo_help);
	rz_cmd_desc_argv_new(rzcmd, root_cd, "pdgs", pdgs_handler, &pdgs_help);
	rz_cmd_desc_argv_new(rzcmd, root_cd, "pdgss", pdgss_handler, &pdgss_help);
	rz_cmd_desc_argv_new(rzcmd, root_cd, "pdgsd", pdgsd_handler, &pdgsd_help);
	rz_cmd_desc_argv_new(rzcmd, root_cd, "pdga", pdga_handler, &pdga_help);
	rz_cmd_desc_argv_new(rzcmd, root_cd, "pdg*", pdgstar_handler, &pdgstar_help);
	SetInitialSleighHome(cfg);

	auto ctx = new PluginContext;
	ctx->root_cd = root_cd;
	*user = ctx;

	return true;
}

static bool rz_ghidra_fini(RzCore *core, void *user)
{
	std::lock_guard<std::recursive_mutex> lock(decompiler_mutex);
	rz_ghidra_lib_fini();

	auto ctx = reinterpret_cast<PluginContext *>(user);
	if(ctx)
	{
		rz_cmd_desc_remove(core->rcmd, ctx->root_cd);
		delete ctx;
	}

	return true;
}

RzCorePlugin rz_core_plugin_ghidra = {
	/* .name = */ "ghidra",
	/* .desc = */ "Ghidra integration",
	/* .license = */ "LGPL3",
	/* .author = */ "thestr4ng3r",
	/* .version = */ nullptr,
	/*.init = */ rz_ghidra_init,
	/*.fini = */ rz_ghidra_fini
};

#ifndef CORELIB
extern "C" {
RZ_API RzLibStruct rizin_plugin = {
	/* .type = */ RZ_LIB_TYPE_CORE,
	/* .data = */ &rz_core_plugin_ghidra,
	/* .version = */ RZ_VERSION,
	/* .free = */ nullptr,
};
}
#endif
