// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

#include "DeobfExprEval.h"
#include "../RizinLoadImage.h"

#include <architecture.hh>
#include <database.hh>
#include <loadimage.hh>
#include <op.hh>

#include <cstdint>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace ghidra;

namespace rz_ghidra_deobf {

namespace {

struct EvalMemoEntry {
	uintb val = 0;
	int depth = 0;
	bool ok = false;
	bool truncated = false;
	bool active = false;
};

using EvalMemo = std::unordered_map<const Varnode *, EvalMemoEntry>;

bool evalConstLoopPhiImpl(
	const Varnode *root,
	const Funcdata &ro_data,
	int depth,
	uintb &out,
	bool &out_truncated);

bool evalExprRec(
	const Varnode *vn,
	const StateEnv &env,
	int depth,
	uintb &out,
	const Funcdata *ro_data,
	EvalMemo &memo,
	bool &out_truncated)
{
	if (!vn)
		return false;
	if (depth > kMaxExprDepth) {
		out_truncated = true;
		return false;
	}
	const int4 out_sz = vn->getSize();
	if (out_sz <= 0 || out_sz > 8)
		return false;
	const uintb out_mask = maskForSize(out_sz);
	if (vn->isConstant()) {
		out = vn->getOffset() & out_mask;
		return true;
	}
	for (int k = 0; k < env.count; ++k) {
		if (env.vns[k] && vn == env.vns[k]) {
			out = env.vals[k] & out_mask;
			return true;
		}
	}
	if (!vn->isWritten())
		return false;

	auto mit = memo.find(vn);
	if (mit != memo.end()) {
		const EvalMemoEntry &entry = mit->second;
		if (entry.active) {
			out_truncated = true;
			return false;
		}
		if (entry.ok) {
			out = entry.val;
			return true;
		}
		if (!entry.truncated)
			return false;
		if (depth >= entry.depth) {
			out_truncated = true;
			return false;
		}
	}

	const PcodeOp *def = vn->getDef();
	if (!def)
		return false;

	EvalMemoEntry &slot = memo[vn];
	slot.active = true;

	bool local_trunc = false;
	uintb res = 0;
	bool ok = false;

	switch (def->code()) {
	case CPUI_COPY:
	case CPUI_CAST:
	case CPUI_INT_ZEXT: {
		uintb a = 0;
		if (evalExprRec(def->getIn(0), env, depth + 1, a, ro_data, memo, local_trunc)) {
			res = a & out_mask;
			ok = true;
		}
		break;
	}
	case CPUI_INT_SEXT: {
		const int4 in_sz = def->getIn(0)->getSize();
		uintb a = 0;
		if (in_sz > 0 && in_sz <= 8 &&
			evalExprRec(def->getIn(0), env, depth + 1, a, ro_data, memo, local_trunc)) {
			res = static_cast<uintb>(signExtend(a, in_sz)) & out_mask;
			ok = true;
		}
		break;
	}
	case CPUI_SUBPIECE: {
		const int4 in_sz = def->getIn(0)->getSize();
		uintb a = 0;
		if (def->getIn(1)->isConstant() && in_sz > 0 && in_sz <= 8 &&
			evalExprRec(def->getIn(0), env, depth + 1, a, ro_data, memo, local_trunc)) {
			uintb trunc_bytes = def->getIn(1)->getOffset();
			if (trunc_bytes >= static_cast<uintb>(in_sz)) {
				res = 0;
			} else {
				res = (a >> (trunc_bytes * 8)) & out_mask;
			}
			ok = true;
		}
		break;
	}
	case CPUI_PIECE: {
		const int4 hi_sz = def->getIn(0)->getSize();
		const int4 lo_sz = def->getIn(1)->getSize();
		uintb hi = 0, lo = 0;
		if (hi_sz > 0 && lo_sz > 0 && hi_sz + lo_sz == out_sz && out_sz <= 8 &&
			evalExprRec(def->getIn(0), env, depth + 1, hi, ro_data, memo, local_trunc) &&
			evalExprRec(def->getIn(1), env, depth + 1, lo, ro_data, memo, local_trunc)) {
			res = ((hi << (lo_sz * 8)) | (lo & maskForSize(lo_sz))) & out_mask;
			ok = true;
		}
		break;
	}
	case CPUI_BOOL_NEGATE: {
		uintb a = 0;
		if (evalExprRec(def->getIn(0), env, depth + 1, a, ro_data, memo, local_trunc)) {
			res = (a == 0) ? 1 : 0;
			ok = true;
		}
		break;
	}
	case CPUI_INT_NEGATE: {
		uintb a = 0;
		if (evalExprRec(def->getIn(0), env, depth + 1, a, ro_data, memo, local_trunc)) {
			res = (~a) & out_mask;
			ok = true;
		}
		break;
	}
	case CPUI_INT_2COMP: {
		uintb a = 0;
		if (evalExprRec(def->getIn(0), env, depth + 1, a, ro_data, memo, local_trunc)) {
			res = (0 - a) & out_mask;
			ok = true;
		}
		break;
	}
	case CPUI_PTRSUB: {
		uintb a = 0, b = 0;
		if (evalExprRec(def->getIn(0), env, depth + 1, a, ro_data, memo, local_trunc) &&
			evalExprRec(def->getIn(1), env, depth + 1, b, ro_data, memo, local_trunc)) {
			res = (a + b) & out_mask;
			ok = true;
		}
		break;
	}
	case CPUI_PTRADD: {
		const int4 idx_sz = (def->numInput() >= 3) ? def->getIn(1)->getSize() : 0;
		uintb base = 0, idx = 0;
		if (def->numInput() >= 3 && def->getIn(2)->isConstant() &&
			idx_sz > 0 && idx_sz <= 8 &&
			evalExprRec(def->getIn(0), env, depth + 1, base, ro_data, memo, local_trunc) &&
			evalExprRec(def->getIn(1), env, depth + 1, idx, ro_data, memo, local_trunc)) {
			uintb elem = def->getIn(2)->getOffset();
			uintb scaled = static_cast<uintb>(signExtend(idx, idx_sz)) * elem;
			res = (base + scaled) & out_mask;
			ok = true;
		}
		break;
	}
	case CPUI_MULTIEQUAL:
		if (ro_data && evalConstLoopPhiImpl(vn, *ro_data, depth + 1, res, local_trunc)) {
			res &= out_mask;
			ok = true;
		}
		break;
	case CPUI_LOAD: {
		if (!ro_data || def->numInput() < 2 || !def->getIn(0)->isConstant())
			break;
		AddrSpace *spc = def->getIn(0)->getSpaceFromConst();
		Architecture *arch = ro_data->getArch();
		if (!spc || !arch || !arch->readonlypropagate || !arch->loader || !arch->symboltab ||
			spc->getType() != IPTR_PROCESSOR || spc == arch->getStackSpace() ||
			(spc != arch->getDefaultDataSpace() && spc != arch->getDefaultCodeSpace()))
			break;
		uintb ptr_off = 0;
		if (!evalExprRec(def->getIn(1), env, depth + 1, ptr_off, ro_data, memo, local_trunc))
			break;
		const uint4 ws = spc->getWordSize();
		const uintb highest = spc->getHighest();
		if (ws == 0 || ptr_off > highest / ws)
			break;
		const uintb byte_off = AddrSpace::addressToByte(ptr_off, ws);
		const uintb span = static_cast<uintb>(out_sz - 1);
		if (span > highest || byte_off > highest - span)
			break;
		bool all_ro = true;
		for (int4 k = 0; k < out_sz; ++k) {
			Address byte_addr(spc, byte_off + static_cast<uintb>(k));
			const uint4 prop = arch->symboltab->getProperty(byte_addr);
			if ((prop & Varnode::readonly) == 0 || (prop & Varnode::volatil) != 0) {
				all_ro = false;
				break;
			}
		}
		if (!all_ro)
			break;
		uint8_t buf[8] = { 0 };
		if (auto *rz_loader = dynamic_cast<RizinLoadImage *>(arch->loader)) {
			if (!rz_loader->tryLoadMapped(buf, out_sz, Address(spc, byte_off)))
				break;
		} else {
			try {
				arch->loader->loadFill(buf, out_sz, Address(spc, byte_off));
			} catch (const LowlevelError &) {
				break;
			}
		}
		uintb val = 0;
		if (spc->isBigEndian()) {
			for (int4 k = 0; k < out_sz; ++k)
				val = (val << 8) | static_cast<uintb>(buf[k]);
		} else {
			for (int4 k = 0; k < out_sz; ++k)
				val |= static_cast<uintb>(buf[k]) << (8 * k);
		}
		res = val & out_mask;
		ok = true;
		break;
	}
	case CPUI_INT_EQUAL:
	case CPUI_INT_NOTEQUAL:
	case CPUI_INT_LESS:
	case CPUI_INT_LESSEQUAL:
	case CPUI_INT_SLESS:
	case CPUI_INT_SLESSEQUAL:
	case CPUI_BOOL_AND:
	case CPUI_BOOL_OR:
	case CPUI_BOOL_XOR:
	case CPUI_INT_ADD:
	case CPUI_INT_SUB:
	case CPUI_INT_AND:
	case CPUI_INT_OR:
	case CPUI_INT_XOR:
	case CPUI_INT_LEFT:
	case CPUI_INT_RIGHT:
	case CPUI_INT_SRIGHT:
	case CPUI_INT_MULT: {
		const int4 in_sz = def->getIn(0)->getSize();
		const int4 in1_sz = def->getIn(1)->getSize();
		if (in_sz <= 0 || in_sz > 8 || in1_sz <= 0 || in1_sz > 8)
			break;
		uintb a = 0, b = 0;
		if (!evalExprRec(def->getIn(0), env, depth + 1, a, ro_data, memo, local_trunc) ||
			!evalExprRec(def->getIn(1), env, depth + 1, b, ro_data, memo, local_trunc))
			break;
		const int4 bits = in_sz * 8;
		ok = true;
		switch (def->code()) {
		case CPUI_INT_EQUAL:
			res = (a == b) ? 1 : 0;
			break;
		case CPUI_INT_NOTEQUAL:
			res = (a != b) ? 1 : 0;
			break;
		case CPUI_INT_LESS:
			res = (a < b) ? 1 : 0;
			break;
		case CPUI_INT_LESSEQUAL:
			res = (a <= b) ? 1 : 0;
			break;
		case CPUI_INT_SLESS:
			res = (signExtend(a, in_sz) < signExtend(b, in_sz)) ? 1 : 0;
			break;
		case CPUI_INT_SLESSEQUAL:
			res = (signExtend(a, in_sz) <= signExtend(b, in_sz)) ? 1 : 0;
			break;
		case CPUI_BOOL_AND:
			res = ((a != 0) && (b != 0)) ? 1 : 0;
			break;
		case CPUI_BOOL_OR:
			res = ((a != 0) || (b != 0)) ? 1 : 0;
			break;
		case CPUI_BOOL_XOR:
			res = ((a != 0) != (b != 0)) ? 1 : 0;
			break;
		case CPUI_INT_ADD:
			res = (a + b) & out_mask;
			break;
		case CPUI_INT_SUB:
			res = (a - b) & out_mask;
			break;
		case CPUI_INT_AND:
			res = (a & b) & out_mask;
			break;
		case CPUI_INT_OR:
			res = (a | b) & out_mask;
			break;
		case CPUI_INT_XOR:
			res = (a ^ b) & out_mask;
			break;
		case CPUI_INT_LEFT:
			res = (b >= static_cast<uintb>(bits)) ? 0 : ((a << b) & out_mask);
			break;
		case CPUI_INT_RIGHT:
			res = (b >= static_cast<uintb>(bits)) ? 0 : ((a >> b) & out_mask);
			break;
		case CPUI_INT_SRIGHT: {
			const uintb in_mask = maskForSize(in_sz);
			const uintb ua = a & in_mask;
			const uintb sign_bit = static_cast<uintb>(1) << (bits - 1);
			const bool is_neg = (ua & sign_bit) != 0;
			if (b >= static_cast<uintb>(bits)) {
				res = is_neg ? out_mask : 0;
			} else if (b == 0) {
				res = ua & out_mask;
			} else {
				uintb shifted = ua >> b;
				if (is_neg) {
					const uintb fill = (~static_cast<uintb>(0) << (bits - static_cast<int4>(b))) & in_mask;
					shifted |= fill;
				}
				res = shifted & out_mask;
			}
			break;
		}
		case CPUI_INT_MULT:
			res = (a * b) & out_mask;
			break;
		default:
			ok = false;
			break;
		}
		break;
	}
	default:
		break;
	}

	EvalMemoEntry &entry = memo[vn];
	entry.active = false;
	if (ok) {
		entry.val = res;
		entry.depth = depth;
		entry.ok = true;
		entry.truncated = false;
		out = res;
		return true;
	}
	if (local_trunc)
		out_truncated = true;
	if (!entry.ok) {
		entry.depth = depth;
		entry.truncated = local_trunc;
	}
	return false;
}

bool evalConstLoopPhiImpl(
	const Varnode *root,
	const Funcdata &ro_data,
	int depth,
	uintb &out,
	bool &out_truncated)
{
	if (!root || !root->isWritten() || root->getSize() <= 0 || root->getSize() > 8)
		return false;
	if (depth > kMaxExprDepth) {
		out_truncated = true;
		return false;
	}
	const PcodeOp *rdef = root->getDef();
	if (!rdef || rdef->code() != CPUI_MULTIEQUAL)
		return false;

	std::unordered_set<const Varnode *> phis;
	std::vector<const Varnode *> work;
	work.push_back(root);
	phis.insert(root);

	bool have_const = false;
	uintb const_val = 0;
	StateEnv empty;
	EvalMemo memo;

	for (size_t wi = 0; wi < work.size(); ++wi) {
		if (work.size() > 16)
			return false;
		const Varnode *cur = work[wi];
		const PcodeOp *def = cur->getDef();
		for (int4 i = 0; i < def->numInput(); ++i) {
			const Varnode *in = def->getIn(i);
			// Unwrap COPY/CAST chain to check for back-edge or nested MULTIEQUAL.
			for (int hop = 0; hop < 4 && in && in->isWritten(); ++hop) {
				const OpCode opc = in->getDef()->code();
				if (opc == CPUI_COPY || opc == CPUI_CAST) {
					in = in->getDef()->getIn(0);
					continue;
				}
				break;
			}
			if (!in)
				return false;
			if (phis.count(in))
				continue;
			if (in->isWritten() && in->getDef() && in->getDef()->code() == CPUI_MULTIEQUAL) {
				if (in->getSize() != root->getSize())
					return false;
				phis.insert(in);
				work.push_back(in);
				continue;
			}
			uintb val = 0;
			bool trunc = false;
			if (!evalExprRec(in, empty, depth + 1, val, &ro_data, memo, trunc)) {
				if (trunc)
					out_truncated = true;
				return false;
			}
			val &= maskForSize(root->getSize());
			if (!have_const) {
				const_val = val;
				have_const = true;
			} else if (val != const_val) {
				return false;
			}
		}
	}
	if (!have_const)
		return false;
	out = const_val;
	return true;
}

} // namespace

uintb maskForSize(int4 size)
{
	if (size <= 0 || size >= 8)
		return ~static_cast<uintb>(0);
	return calc_mask(size);
}

intb signExtend(uintb val, int4 size)
{
	if (size <= 0 || size >= 8)
		return static_cast<intb>(val);
	uintb signbit = static_cast<uintb>(1) << (size * 8 - 1);
	val &= maskForSize(size);
	if (val & signbit)
		val |= ~maskForSize(size);
	return static_cast<intb>(val);
}

bool evalConstLoopPhi(const Varnode *root, const Funcdata &ro_data, int depth, uintb &out)
{
	bool truncated = false;
	return evalConstLoopPhiImpl(root, ro_data, depth, out, truncated);
}

bool evalExprWithState(
	const Varnode *vn,
	const StateEnv &env,
	uintb &out,
	const Funcdata *ro_data)
{
	EvalMemo memo;
	bool truncated = false;
	return evalExprRec(vn, env, 0, out, ro_data, memo, truncated);
}

bool evalConstOnly(const Varnode *vn, uintb &out)
{
	StateEnv empty;
	return evalExprWithState(vn, empty, out);
}

const BlockBasic *lookupJumpTableTarget(const JumpTable *jt, const BlockBasic *bb, uintb label_val)
{
	if (!jt || !bb || !jt->isRecovered() || !jt->isLabelled() || jt->isPartial())
		return nullptr;

	// Fail closed if any entry in the jump table lacks a valid label (NO_LABEL).
	const int4 nentries = jt->numEntries();
	if (nentries <= 0)
		return nullptr;
	for (int4 idx = 0; idx < nentries; ++idx) {
		if (jt->getLabelByIndex(idx) == JumpValues::NO_LABEL)
			return nullptr;
	}

	const BlockBasic *matched = nullptr;
	for (int4 s = 0; s < bb->sizeOut(); ++s) {
		const FlowBlock *out_bl = bb->getOut(s);
		const int4 nidx = jt->numIndicesByBlock(out_bl);
		for (int4 k = 0; k < nidx; ++k) {
			const int4 idx = jt->getIndexByBlock(out_bl, k);
			if (idx < 0 || idx >= nentries)
				return nullptr;
			const uintb lab = jt->getLabelByIndex(idx);
			if (lab == JumpValues::NO_LABEL)
				return nullptr;
			if (lab == label_val) {
				if (matched && matched != out_bl)
					return nullptr;
				matched = static_cast<const BlockBasic *>(out_bl);
			}
		}
	}

	if (!matched && jt->hasFoldedDefault()) {
		const int4 def_slot = jt->getDefaultBlock();
		if (def_slot >= 0 && def_slot < bb->sizeOut())
			matched = static_cast<const BlockBasic *>(bb->getOut(def_slot));
	}
	return matched;
}

} // namespace rz_ghidra_deobf
