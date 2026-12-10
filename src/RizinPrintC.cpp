// SPDX-FileCopyrightText: 2019-2021 Florian Märkl <info@florianmaerkl.de>
// SPDX-License-Identifier: LGPL-3.0-or-later

#include "RizinPrintC.h"
#include "RizinArchitecture.h"

#include <varnode.hh>
#include <architecture.hh>
#include <funcdata.hh>

#include <rz_core.h>

#include "RizinUtils.h"

using namespace ghidra;

// Constructing this registers the capability
RizinPrintCCapability RizinPrintCCapability::inst;

RizinPrintCCapability::RizinPrintCCapability(void)
{
	name = "rizin-c-language";
	isdefault = false;
}

PrintLanguage *RizinPrintCCapability::buildLanguage(Architecture *glb)
{
	return new RizinPrintC(glb, name);
}

RizinPrintC::RizinPrintC(Architecture *g, const string &nm)
	: PrintC(g, nm), option_space_after_comma(false)
{
}

void RizinPrintC::setSpaceAfterComma(bool val)
{
	option_space_after_comma = val;
	comma.print1 = val ? ", " : ",";
}

void RizinPrintC::resetDefaults(void)
{
	PrintC::resetDefaults();
	setSpaceAfterComma(false);
}

void RizinPrintC::emitRizinPrototypeInputs(const FuncProto *proto)
{
	int4 sz = proto->numParams();

	if(sz == 0)
		emit->print(KEYWORD_VOID, EmitMarkup::keyword_color);
	else
	{
		bool printComma = false;
		for(int4 i = 0; i < sz; ++i)
		{
			if(printComma)
			{
				emit->print(COMMA);
				if(option_space_after_comma)
					emit->spaces(1);
			}
			ProtoParameter *param = proto->getParam(i);
			if(isSet(hide_thisparam) && param->isThisPointer())
				continue;
			Symbol *sym = param->getSymbol();
			printComma = true;
			if(sym != (Symbol *)0)
				emitVarDecl(sym);
			else
			{
				// Emit type without name, if there is no backing symbol
				pushTypeStart(param->getType(), true);
				pushAtom(Atom(EMPTY_STRING, blanktoken, EmitMarkup::no_color));
				pushTypeEnd(param->getType());
				recurse();
			}
		}
	}
	if(proto->isDotdotdot())
	{
		if(sz != 0)
		{
			emit->print(COMMA);
			if(option_space_after_comma)
				emit->spaces(1);
		}
		emit->print(DOTDOTDOT);
	}
}

void RizinPrintC::emitFunctionDeclaration(const Funcdata *fd)
{
	const FuncProto *proto = &fd->getFuncProto();
	int4 id = emit->beginFuncProto();
	emitPrototypeOutput(proto, fd);
	emit->spaces(1);
	if(option_convention)
	{
		if(proto->printModelInDecl())
		{
			Emit::syntax_highlight highlight = proto->isModelUnknown() ? Emit::error_color : Emit::keyword_color;
			emit->print(proto->getModelName(), highlight);
			emit->spaces(1);
		}
	}
	int4 id1 = emit->openGroup();
	emitSymbolScope(fd->getSymbol());
	emit->tagFuncName(fd->getDisplayName(), EmitMarkup::funcname_color, fd, (PcodeOp *)0);
	if(proto->isNoReturn())
		emit->print(" noreturn ", EmitMarkup::no_color);

	emit->spaces(function_call.spacing, function_call.bump);
	int4 id2 = emit->openParen(OPEN_PAREN);
	emit->spaces(0, function_call.bump);
	pushScope(fd->getScopeLocal()); // Enter the function's scope for parameters
	emitRizinPrototypeInputs(proto);
	emit->closeParen(CLOSE_PAREN, id2);
	emit->closeGroup(id1);

	emit->endFuncProto(id);
}

void RizinPrintC::pushUnnamedLocation(const Address &addr, const Varnode *vn, const PcodeOp *op)
{
	// print (*(type *)0x0000...) instead of ram00000...
	AddrSpace *space = addr.getSpace();
	if(space->getType() == IPTR_PROCESSOR)
	{
		pushOp(&dereference, op);
		auto type = glb->types->getTypePointer(space->getAddrSize(), vn->getType(), space->getWordSize());
		pushConstant(addr.getOffset(), type, vartoken, vn, op, 0);
	}
	else
	{
		PrintC::pushUnnamedLocation(addr,vn, op);
	}
}

std::string RizinPrintC::genericFunctionName(const ghidra::Address &addr)
{
	auto arch = dynamic_cast<RizinArchitecture *>(glb);
	if (arch) {
		RzCoreLock core(arch->getCore());
		const RzList *flags = rz_flag_get_list(core->flags, addr.getOffset());
		if(flags)
		{
			RzListIter *iter;
			void *pos;
			rz_list_foreach(flags, iter, pos)
			{
				auto flag = reinterpret_cast<RzFlagItem *>(pos);
				if(flag->space && flag->space->name && !strcmp(flag->space->name, RZ_FLAGS_FS_SECTIONS))
					continue;
				if(core->flags->realnames && flag->realname)
					return flag->realname;
				return flag->name;
			}
		}
	}
	return PrintC::genericFunctionName(addr);
}
