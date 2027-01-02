// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

#include "DeobfZ3Mba.h"

#include <block.hh>
#include <op.hh>
#include <varnode.hh>

#ifdef RZ_GHIDRA_ENABLE_Z3
#include <z3++.h>
#endif

#include <algorithm>
#include <array>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace ghidra;

namespace rz_ghidra_deobf {

#ifndef RZ_GHIDRA_ENABLE_Z3

int4 ActionDeobfZ3Mba::apply(Funcdata &data)
{
	if (data.isJumptableRecoveryOn())
		return 0;
	if (!warned_unavailable) {
		data.warningHeader("[rz-ghidra] ghidra.deobf.z3 enabled but built without ENABLE_Z3");
		warned_unavailable = true;
	}
	return 0;
}

#else

namespace {

constexpr int kMaxZ3QueriesPerFunc = 20;
constexpr unsigned kZ3TimeoutMs = 50;
constexpr int kMinTreeOps = 5;
constexpr int kMaxTreeOps = 64;
constexpr int kMaxTreeDepth = 16;
constexpr size_t kMaxLeaves = 4;
constexpr size_t kMaxCorners = size_t(1) << kMaxLeaves;
constexpr size_t kNumSamples = 12;
constexpr size_t kMaxLinearTerms = 8;

constexpr std::array<std::array<uint64_t, kMaxLeaves>, kNumSamples> kSampleInputs = {{
	// 0..3: all-ones on each individual leaf (used for AND mask extraction + bit coverage)
	{ 0xffffffffffffffffULL, 0x0000000000000000ULL, 0x0000000000000000ULL, 0x0000000000000000ULL },
	{ 0x0000000000000000ULL, 0xffffffffffffffffULL, 0x0000000000000000ULL, 0x0000000000000000ULL },
	{ 0x0000000000000000ULL, 0x0000000000000000ULL, 0xffffffffffffffffULL, 0x0000000000000000ULL },
	{ 0x0000000000000000ULL, 0x0000000000000000ULL, 0x0000000000000000ULL, 0xffffffffffffffffULL },
	// 4: all-ones across all leaves
	{ 0xffffffffffffffffULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL, 0xffffffffffffffffULL },
	// 5..11: diverse 8/16/32/64-bit structured and pseudo-random vectors
	{ 0xffffffffffffffffULL, 0x5555555555555555ULL, 0xaaaaaaaaaaaaaaaaULL, 0x3333333333333333ULL },
	{ 0x123456789abcdef1ULL, 0xfedcba9876543213ULL, 0x0f0f0f0f0f0f0f0dULL, 0xa5a5a5a5a5a5a5a7ULL },
	{ 0x8000000080008080ULL, 0x7fffffff7fff7f7fULL, 0xdeadbeefcafebabeULL, 0x0123456789abcdefULL },
	{ 0x3141592653589793ULL, 0x2718281828459045ULL, 0x1337c0de42424242ULL, 0x5a5a5a5a96969696ULL },
	{ 0x0000000000000002ULL, 0x0000000000000003ULL, 0x0000000000000005ULL, 0x0000000000000007ULL },
	{ 0x0102030405060708ULL, 0x1122334455667788ULL, 0x89abcdef01234567ULL, 0xf0e1d2c3b4a59687ULL },
	{ 0x9e3779b97f4a7c15ULL, 0xbf58476d1ce4e5b9ULL, 0x94d049bb133111ebULL, 0x2545f4914f6cdd1dULL },
}};

uint64_t maskForBytes(int4 size)
{
	if (size <= 0 || size >= 8)
		return ~uint64_t(0);
	return (uint64_t(1) << (size * 8)) - 1;
}

uint64_t signBitForBytes(int4 size)
{
	if (size <= 0 || size >= 8)
		return uint64_t(1) << 63;
	return uint64_t(1) << (size * 8 - 1);
}

int64_t signExtendBytes(uint64_t val, int4 size)
{
	if (size <= 0 || size >= 8)
		return static_cast<int64_t>(val);
	uint64_t mask = maskForBytes(size);
	uint64_t signbit = signBitForBytes(size);
	val &= mask;
	if (val & signbit)
		val |= ~mask;
	return static_cast<int64_t>(val);
}

bool isMbaRootOp(OpCode opc)
{
	switch (opc) {
	case CPUI_INT_ADD:
	case CPUI_INT_SUB:
	case CPUI_INT_XOR:
	case CPUI_INT_AND:
	case CPUI_INT_OR:
	case CPUI_INT_MULT:
	case CPUI_INT_NEGATE:
	case CPUI_INT_2COMP:
	case CPUI_INT_LEFT:
		return true;
	default:
		return false;
	}
}

bool isSupportedTreeOp(OpCode opc)
{
	switch (opc) {
	case CPUI_COPY:
	case CPUI_CAST:
	case CPUI_INT_ADD:
	case CPUI_INT_SUB:
	case CPUI_INT_XOR:
	case CPUI_INT_AND:
	case CPUI_INT_OR:
	case CPUI_INT_MULT:
	case CPUI_INT_NEGATE:
	case CPUI_INT_2COMP:
	case CPUI_INT_LEFT:
	case CPUI_INT_RIGHT:
	case CPUI_INT_SRIGHT:
	case CPUI_INT_ZEXT:
	case CPUI_INT_SEXT:
	case CPUI_SUBPIECE:
	case CPUI_PIECE:
		return true;
	default:
		return false;
	}
}

bool isSupportedWidth(int4 sz)
{
	return sz == 1 || sz == 2 || sz == 4 || sz == 8;
}

bool validateOpInvariants(const Varnode *vn, const PcodeOp *def)
{
	if (!vn || !def || !isSupportedWidth(vn->getSize()))
		return false;
	const int4 out_sz = vn->getSize();
	switch (def->code()) {
	case CPUI_COPY:
	case CPUI_CAST:
	case CPUI_INT_NEGATE:
	case CPUI_INT_2COMP:
		return def->numInput() == 1 && def->getIn(0) != nullptr &&
			def->getIn(0)->getSize() == out_sz;
	case CPUI_INT_ZEXT:
	case CPUI_INT_SEXT:
		return def->numInput() == 1 && def->getIn(0) != nullptr &&
			isSupportedWidth(def->getIn(0)->getSize()) &&
			def->getIn(0)->getSize() <= out_sz;
	case CPUI_SUBPIECE:
		return def->numInput() == 2 && def->getIn(0) != nullptr && def->getIn(1) != nullptr &&
			def->getIn(1)->isConstant() &&
			isSupportedWidth(def->getIn(0)->getSize());
	case CPUI_PIECE:
		return def->numInput() == 2 && def->getIn(0) != nullptr && def->getIn(1) != nullptr &&
			isSupportedWidth(def->getIn(0)->getSize()) &&
			isSupportedWidth(def->getIn(1)->getSize()) &&
			(def->getIn(0)->getSize() + def->getIn(1)->getSize() == out_sz);
	case CPUI_INT_ADD:
	case CPUI_INT_SUB:
	case CPUI_INT_XOR:
	case CPUI_INT_AND:
	case CPUI_INT_OR:
	case CPUI_INT_MULT:
		return def->numInput() == 2 && def->getIn(0) != nullptr && def->getIn(1) != nullptr &&
			def->getIn(0)->getSize() == out_sz &&
			def->getIn(1)->getSize() == out_sz;
	case CPUI_INT_LEFT:
	case CPUI_INT_RIGHT:
	case CPUI_INT_SRIGHT:
		return def->numInput() == 2 && def->getIn(0) != nullptr && def->getIn(1) != nullptr &&
			def->getIn(0)->getSize() == out_sz &&
			isSupportedWidth(def->getIn(1)->getSize());
	default:
		return false;
	}
}

template <typename T>
struct ActiveGuard {
	std::unordered_set<T> &set;
	T key;
	bool owned = false;

	ActiveGuard(std::unordered_set<T> &s, T k) : set(s), key(k)
	{
		owned = set.insert(key).second;
	}
	~ActiveGuard()
	{
		if (owned)
			set.erase(key);
	}
	ActiveGuard(const ActiveGuard &) = delete;
	ActiveGuard &operator=(const ActiveGuard &) = delete;
};

struct SubtreeInfo {
	std::vector<Varnode *> leaves;
	std::unordered_map<const Varnode *, size_t> leaf_index;
	std::unordered_map<const PcodeOp *, bool> visited_ops;
	int op_count = 0;
};

bool addLeaf(Varnode *vn, int4 root_size, SubtreeInfo &info)
{
	if (!vn || vn->getSize() != root_size || vn->isFree())
		return false;
	if (info.leaf_index.find(vn) == info.leaf_index.end()) {
		if (info.leaves.size() >= kMaxLeaves)
			return false;
		info.leaf_index[vn] = info.leaves.size();
		info.leaves.push_back(vn);
	}
	return true;
}

bool collectSubtree(
	Varnode *vn,
	int4 root_size,
	int depth,
	SubtreeInfo &info,
	std::unordered_set<const PcodeOp *> &active);

bool expandDef(
	PcodeOp *def,
	int4 root_size,
	int depth,
	SubtreeInfo &info,
	std::unordered_set<const PcodeOp *> &active)
{
	if (active.find(def) != active.end())
		return false;
	if (info.visited_ops.find(def) != info.visited_ops.end())
		return true;
	if (info.op_count >= kMaxTreeOps)
		return false;

	ActiveGuard<const PcodeOp *> guard(active, def);
	if (!guard.owned)
		return false;

	if (def->code() != CPUI_COPY && def->code() != CPUI_CAST)
		info.op_count += 1;

	const int4 nin = (def->code() == CPUI_SUBPIECE) ? 1 : def->numInput();
	for (int4 i = 0; i < nin; ++i) {
		if (!collectSubtree(def->getIn(i), root_size, depth + 1, info, active))
			return false;
	}
	info.visited_ops[def] = true;
	return true;
}

bool collectSubtree(
	Varnode *vn,
	int4 root_size,
	int depth,
	SubtreeInfo &info,
	std::unordered_set<const PcodeOp *> &active)
{
	if (!vn || depth > kMaxTreeDepth)
		return false;
	if (!isSupportedWidth(vn->getSize()))
		return false;
	if (vn->isConstant())
		return true;
	if (info.leaf_index.find(vn) != info.leaf_index.end())
		return true;

	PcodeOp *def = vn->isWritten() ? vn->getDef() : nullptr;
	const bool can_expand = (def != nullptr) && isSupportedTreeOp(def->code()) && validateOpInvariants(vn, def);

	if (depth == 0) {
		if (!can_expand)
			return false;
		return expandDef(def, root_size, depth, info, active);
	}

	if (!can_expand)
		return addLeaf(vn, root_size, info);

	if (active.find(def) != active.end())
		return false;
	if (info.visited_ops.find(def) != info.visited_ops.end())
		return true;

	// Stop at width-changing boundaries (e.g. SUBPIECE(rdi_8, 0) for 32-bit args on x86-64)
	// so the root-width value itself becomes a clean symbolic leaf; if the inner expression
	// is itself composed of supported ops (e.g. PIECE/SUBPIECE lane splits), try expanding
	// and roll back to a leaf if it bottoms out on non-root-width leaves.
	if (vn->getSize() == root_size) {
		const OpCode opc = def->code();
		if ((opc == CPUI_SUBPIECE || opc == CPUI_INT_ZEXT || opc == CPUI_INT_SEXT) &&
			def->getIn(0)->getSize() != root_size) {
			Varnode *in0 = def->getIn(0);
			if (!in0->isWritten() || !in0->getDef() || !isSupportedTreeOp(in0->getDef()->code()))
				return addLeaf(vn, root_size, info);
			SubtreeInfo saved = info;
			if (expandDef(def, root_size, depth, info, active))
				return true;
			info = std::move(saved);
			return addLeaf(vn, root_size, info);
		}
		if (opc == CPUI_PIECE) {
			SubtreeInfo saved = info;
			if (expandDef(def, root_size, depth, info, active))
				return true;
			info = std::move(saved);
			return addLeaf(vn, root_size, info);
		}
	}

	return expandDef(def, root_size, depth, info, active);
}

uint64_t mixHash(uint64_t h, uint64_t v)
{
	h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
	return h;
}

uint64_t hashSubtreeRec(
	const Varnode *vn,
	const SubtreeInfo &info,
	int depth,
	std::unordered_set<const Varnode *> &active,
	std::unordered_map<const Varnode *, uint64_t> &memo)
{
	if (!vn)
		return 0xdeadbeefcafebabeULL;
	auto mit = memo.find(vn);
	if (mit != memo.end())
		return mit->second;
	if (depth > kMaxTreeDepth)
		return 0xdeadbeefcafebabeULL;

	uint64_t h = 0xcbf29ce484222325ULL;
	h = mixHash(h, static_cast<uint64_t>(vn->getSize()));
	if (vn->isConstant()) {
		h = mixHash(h, 1ULL);
		h = mixHash(h, vn->getOffset() & maskForBytes(vn->getSize()));
		memo.emplace(vn, h);
		return h;
	}
	auto lit = info.leaf_index.find(vn);
	if (lit != info.leaf_index.end()) {
		h = mixHash(h, 2ULL);
		h = mixHash(h, static_cast<uint64_t>(lit->second));
		h = mixHash(h, static_cast<uint64_t>(vn->getCreateIndex()));
		const PcodeOp *ldef = vn->isWritten() ? vn->getDef() : nullptr;
		h = mixHash(h, ldef ? static_cast<uint64_t>(ldef->code()) : 0ULL);
		memo.emplace(vn, h);
		return h;
	}
	if (!vn->isWritten() || !vn->getDef()) {
		h = mixHash(h, 3ULL);
		memo.emplace(vn, h);
		return h;
	}
	ActiveGuard<const Varnode *> guard(active, vn);
	if (!guard.owned)
		return 0xbadc0ffee0ddf00dULL;

	const PcodeOp *def = vn->getDef();
	h = mixHash(h, 4ULL);
	h = mixHash(h, static_cast<uint64_t>(def->code()));
	h = mixHash(h, static_cast<uint64_t>(def->numInput()));
	if (def->code() == CPUI_SUBPIECE && def->numInput() == 2 && def->getIn(0) && def->getIn(1)) {
		h = mixHash(h, hashSubtreeRec(def->getIn(0), info, depth + 1, active, memo));
		h = mixHash(h, def->getIn(1)->getOffset());
	} else {
		for (int4 i = 0; i < def->numInput(); ++i)
			h = mixHash(h, hashSubtreeRec(def->getIn(i), info, depth + 1, active, memo));
	}
	memo.emplace(vn, h);
	return h;
}

uint64_t computeSubtreeHash(const Varnode *root, const SubtreeInfo &info)
{
	std::unordered_set<const Varnode *> active;
	std::unordered_map<const Varnode *, uint64_t> memo;
	uint64_t h = hashSubtreeRec(root, info, 0, active, memo);
	return mixHash(h, static_cast<uint64_t>(root->getCreateIndex()));
}

bool evalConcrete(
	const Varnode *vn,
	const SubtreeInfo &info,
	const std::array<uint64_t, kMaxLeaves> &vals,
	int depth,
	std::unordered_set<const Varnode *> &active,
	std::unordered_map<const Varnode *, uint64_t> &memo,
	uint64_t &out)
{
	if (!vn)
		return false;
	auto mit = memo.find(vn);
	if (mit != memo.end()) {
		out = mit->second;
		return true;
	}
	if (depth > kMaxTreeDepth || !isSupportedWidth(vn->getSize()))
		return false;

	const int4 sz = vn->getSize();
	const uint64_t mask = maskForBytes(sz);
	if (vn->isConstant()) {
		out = vn->getOffset() & mask;
		memo.emplace(vn, out);
		return true;
	}
	auto lit = info.leaf_index.find(vn);
	if (lit != info.leaf_index.end()) {
		if (lit->second >= vals.size())
			return false;
		out = vals[lit->second] & mask;
		memo.emplace(vn, out);
		return true;
	}
	if (!vn->isWritten())
		return false;
	const PcodeOp *def = vn->getDef();
	if (!validateOpInvariants(vn, def))
		return false;

	ActiveGuard<const Varnode *> guard(active, vn);
	if (!guard.owned)
		return false;

	uint64_t a = 0, b = 0;
	switch (def->code()) {
	case CPUI_COPY:
	case CPUI_CAST:
	case CPUI_INT_ZEXT:
		if (!evalConcrete(def->getIn(0), info, vals, depth + 1, active, memo, a))
			return false;
		out = a & mask;
		memo.emplace(vn, out);
		return true;
	case CPUI_INT_SEXT:
		if (!evalConcrete(def->getIn(0), info, vals, depth + 1, active, memo, a))
			return false;
		out = static_cast<uint64_t>(signExtendBytes(a, def->getIn(0)->getSize())) & mask;
		memo.emplace(vn, out);
		return true;
	case CPUI_SUBPIECE: {
		if (!evalConcrete(def->getIn(0), info, vals, depth + 1, active, memo, a))
			return false;
		const uint64_t sh_bytes = def->getIn(1)->getOffset();
		const uint64_t in_size = static_cast<uint64_t>(def->getIn(0)->getSize());
		if (sh_bytes >= in_size) {
			out = 0;
		} else {
			out = (a >> (sh_bytes * 8)) & mask;
		}
		memo.emplace(vn, out);
		return true;
	}
	case CPUI_PIECE: {
		if (!evalConcrete(def->getIn(0), info, vals, depth + 1, active, memo, a) ||
			!evalConcrete(def->getIn(1), info, vals, depth + 1, active, memo, b))
			return false;
		const unsigned lo_bits = static_cast<unsigned>(def->getIn(1)->getSize() * 8);
		out = ((a << lo_bits) | b) & mask;
		memo.emplace(vn, out);
		return true;
	}
	case CPUI_INT_NEGATE:
		if (!evalConcrete(def->getIn(0), info, vals, depth + 1, active, memo, a))
			return false;
		out = (~a) & mask;
		memo.emplace(vn, out);
		return true;
	case CPUI_INT_2COMP:
		if (!evalConcrete(def->getIn(0), info, vals, depth + 1, active, memo, a))
			return false;
		out = (0 - a) & mask;
		memo.emplace(vn, out);
		return true;
	case CPUI_INT_ADD:
	case CPUI_INT_SUB:
	case CPUI_INT_XOR:
	case CPUI_INT_AND:
	case CPUI_INT_OR:
	case CPUI_INT_MULT:
	case CPUI_INT_LEFT:
	case CPUI_INT_RIGHT:
	case CPUI_INT_SRIGHT: {
		if (!evalConcrete(def->getIn(0), info, vals, depth + 1, active, memo, a) ||
			!evalConcrete(def->getIn(1), info, vals, depth + 1, active, memo, b))
			return false;
		const unsigned bits = static_cast<unsigned>(sz * 8);
		switch (def->code()) {
		case CPUI_INT_ADD:
			out = (a + b) & mask;
			break;
		case CPUI_INT_SUB:
			out = (a - b) & mask;
			break;
		case CPUI_INT_XOR:
			out = (a ^ b) & mask;
			break;
		case CPUI_INT_AND:
			out = (a & b) & mask;
			break;
		case CPUI_INT_OR:
			out = (a | b) & mask;
			break;
		case CPUI_INT_MULT:
			out = (a * b) & mask;
			break;
		case CPUI_INT_LEFT:
			out = (b >= bits) ? 0 : ((a << b) & mask);
			break;
		case CPUI_INT_RIGHT:
			out = (b >= bits) ? 0 : ((a >> b) & mask);
			break;
		case CPUI_INT_SRIGHT: {
			const int64_t sa = signExtendBytes(a, sz);
			if (b == 0) {
				out = a & mask;
			} else if (b >= bits) {
				out = (sa < 0) ? mask : 0;
			} else {
				uint64_t u = static_cast<uint64_t>(sa);
				uint64_t shifted = u >> b;
				if (sa < 0)
					shifted |= (~uint64_t(0)) << (64 - b);
				out = shifted & mask;
			}
			break;
		}
		default:
			return false;
		}
		memo.emplace(vn, out);
		return true;
	}
	default:
		return false;
	}
}

std::optional<z3::expr> buildZ3Expr(
	const Varnode *vn,
	const SubtreeInfo &info,
	z3::context &ctx,
	const std::vector<z3::expr> &leaf_vars,
	int depth,
	std::unordered_set<const Varnode *> &active,
	std::unordered_map<const Varnode *, z3::expr> &memo)
{
	if (!vn)
		return std::nullopt;
	auto mit = memo.find(vn);
	if (mit != memo.end())
		return mit->second;
	if (depth > kMaxTreeDepth || !isSupportedWidth(vn->getSize()))
		return std::nullopt;

	const unsigned bits = static_cast<unsigned>(vn->getSize() * 8);
	if (vn->isConstant()) {
		z3::expr e = ctx.bv_val(static_cast<uint64_t>(vn->getOffset() & maskForBytes(vn->getSize())), bits);
		memo.emplace(vn, e);
		return e;
	}
	auto lit = info.leaf_index.find(vn);
	if (lit != info.leaf_index.end()) {
		if (lit->second >= leaf_vars.size())
			return std::nullopt;
		memo.emplace(vn, leaf_vars[lit->second]);
		return leaf_vars[lit->second];
	}

	if (!vn->isWritten())
		return std::nullopt;
	const PcodeOp *def = vn->getDef();
	if (!validateOpInvariants(vn, def))
		return std::nullopt;

	ActiveGuard<const Varnode *> guard(active, vn);
	if (!guard.owned)
		return std::nullopt;

	auto get = [&](const Varnode *in) -> std::optional<z3::expr> {
		return buildZ3Expr(in, info, ctx, leaf_vars, depth + 1, active, memo);
	};

	std::optional<z3::expr> res;
	switch (def->code()) {
	case CPUI_COPY:
	case CPUI_CAST:
		res = get(def->getIn(0));
		break;
	case CPUI_INT_ZEXT: {
		auto a = get(def->getIn(0));
		if (!a)
			return std::nullopt;
		unsigned in_bits = static_cast<unsigned>(def->getIn(0)->getSize() * 8);
		res = (bits > in_bits) ? z3::zext(*a, bits - in_bits) : *a;
		break;
	}
	case CPUI_INT_SEXT: {
		auto a = get(def->getIn(0));
		if (!a)
			return std::nullopt;
		unsigned in_bits = static_cast<unsigned>(def->getIn(0)->getSize() * 8);
		res = (bits > in_bits) ? z3::sext(*a, bits - in_bits) : *a;
		break;
	}
	case CPUI_SUBPIECE: {
		auto a = get(def->getIn(0));
		if (!a)
			return std::nullopt;
		const uint64_t sh_bytes = def->getIn(1)->getOffset();
		const uint64_t in_size = static_cast<uint64_t>(def->getIn(0)->getSize());
		if (sh_bytes >= in_size) {
			res = ctx.bv_val(0, bits);
		} else {
			const unsigned in_bits = static_cast<unsigned>(in_size * 8);
			const unsigned lo = static_cast<unsigned>(sh_bytes * 8);
			const unsigned hi = lo + bits - 1;
			if (hi >= in_bits) {
				z3::expr part = a->extract(in_bits - 1, lo);
				res = z3::zext(part, hi - (in_bits - 1));
			} else {
				res = a->extract(hi, lo);
			}
		}
		break;
	}
	case CPUI_PIECE: {
		auto hi = get(def->getIn(0));
		auto lo = get(def->getIn(1));
		if (!hi || !lo)
			return std::nullopt;
		res = z3::concat(*hi, *lo);
		break;
	}
	case CPUI_INT_NEGATE: {
		auto a = get(def->getIn(0));
		if (!a)
			return std::nullopt;
		res = ~(*a);
		break;
	}
	case CPUI_INT_2COMP: {
		auto a = get(def->getIn(0));
		if (!a)
			return std::nullopt;
		res = -(*a);
		break;
	}
	case CPUI_INT_ADD:
	case CPUI_INT_SUB:
	case CPUI_INT_XOR:
	case CPUI_INT_AND:
	case CPUI_INT_OR:
	case CPUI_INT_MULT: {
		auto a = get(def->getIn(0));
		auto b = get(def->getIn(1));
		if (!a || !b)
			return std::nullopt;
		switch (def->code()) {
		case CPUI_INT_ADD:  res = *a + *b; break;
		case CPUI_INT_SUB:  res = *a - *b; break;
		case CPUI_INT_XOR:  res = *a ^ *b; break;
		case CPUI_INT_AND:  res = *a & *b; break;
		case CPUI_INT_OR:   res = *a | *b; break;
		case CPUI_INT_MULT: res = *a * *b; break;
		default: return std::nullopt;
		}
		break;
	}
	case CPUI_INT_LEFT:
	case CPUI_INT_RIGHT:
	case CPUI_INT_SRIGHT: {
		auto a = get(def->getIn(0));
		auto b = get(def->getIn(1));
		if (!a || !b)
			return std::nullopt;
		const unsigned b_bits = static_cast<unsigned>(def->getIn(1)->getSize() * 8);
		if (def->code() == CPUI_INT_LEFT) {
			if (b_bits < bits) {
				res = z3::shl(*a, z3::zext(*b, bits - b_bits));
			} else if (b_bits > bits) {
				z3::expr oob = z3::uge(*b, ctx.bv_val(static_cast<uint64_t>(bits), b_bits));
				res = z3::ite(oob, ctx.bv_val(0, bits), z3::shl(*a, b->extract(bits - 1, 0)));
			} else {
				res = z3::shl(*a, *b);
			}
		} else if (def->code() == CPUI_INT_RIGHT) {
			if (b_bits < bits) {
				res = z3::lshr(*a, z3::zext(*b, bits - b_bits));
			} else if (b_bits > bits) {
				z3::expr oob = z3::uge(*b, ctx.bv_val(static_cast<uint64_t>(bits), b_bits));
				res = z3::ite(oob, ctx.bv_val(0, bits), z3::lshr(*a, b->extract(bits - 1, 0)));
			} else {
				res = z3::lshr(*a, *b);
			}
		} else {
			if (b_bits < bits) {
				res = z3::ashr(*a, z3::zext(*b, bits - b_bits));
			} else if (b_bits > bits) {
				z3::expr oob = z3::uge(*b, ctx.bv_val(static_cast<uint64_t>(bits), b_bits));
				z3::expr sign_fill = z3::ashr(*a, ctx.bv_val(static_cast<uint64_t>(bits - 1), bits));
				res = z3::ite(oob, sign_fill, z3::ashr(*a, b->extract(bits - 1, 0)));
			} else {
				res = z3::ashr(*a, *b);
			}
		}
		break;
	}
	default:
		return std::nullopt;
	}

	if (!res)
		return std::nullopt;
	memo.emplace(vn, *res);
	return res;
}

enum class TermKind : uint8_t {
	VAR,     // x_a
	AND,     // x_a & x_b
	OR,      // x_a | x_b
	XOR,     // x_a ^ x_b
	MULT,    // x_a * x_b
	AND_NOT, // x_a & ~x_b
	CONJ3,   // x_a & x_b & x_c
	CONJ4    // x_a & x_b & x_c & x_d
};

struct LinearTerm {
	TermKind kind = TermKind::VAR;
	uint8_t a = 0;
	uint8_t b = 0;
	uint8_t c = 0;
	uint8_t d = 0;
	uint64_t coeff = 0;

	bool sameBasis(const LinearTerm &o) const
	{
		return kind == o.kind && a == o.a && b == o.b && c == o.c && d == o.d;
	}
	bool operator==(const LinearTerm &o) const
	{
		return sameBasis(o) && coeff == o.coeff;
	}
};

int termBuildCost(const LinearTerm &t)
{
	switch (t.kind) {
	case TermKind::VAR:     return 0;
	case TermKind::AND:
	case TermKind::OR:
	case TermKind::XOR:
	case TermKind::MULT:    return 1;
	case TermKind::AND_NOT:
	case TermKind::CONJ3:   return 2;
	case TermKind::CONJ4:   return 3;
	}
	return 0;
}

uint64_t evalTerm(const LinearTerm &t, const std::array<uint64_t, kMaxLeaves> &v, uint64_t mask)
{
	switch (t.kind) {
	case TermKind::VAR:     return v[t.a] & mask;
	case TermKind::AND:     return (v[t.a] & v[t.b]) & mask;
	case TermKind::OR:      return (v[t.a] | v[t.b]) & mask;
	case TermKind::XOR:     return (v[t.a] ^ v[t.b]) & mask;
	case TermKind::MULT:    return (v[t.a] * v[t.b]) & mask;
	case TermKind::AND_NOT: return (v[t.a] & (~v[t.b])) & mask;
	case TermKind::CONJ3:   return (v[t.a] & v[t.b] & v[t.c]) & mask;
	case TermKind::CONJ4:   return (v[t.a] & v[t.b] & v[t.c] & v[t.d]) & mask;
	}
	return 0;
}

std::optional<z3::expr> termToZ3(const LinearTerm &t, const std::vector<z3::expr> &vars)
{
	switch (t.kind) {
	case TermKind::VAR:     return vars[t.a];
	case TermKind::AND:     return vars[t.a] & vars[t.b];
	case TermKind::OR:      return vars[t.a] | vars[t.b];
	case TermKind::XOR:     return vars[t.a] ^ vars[t.b];
	case TermKind::MULT:    return vars[t.a] * vars[t.b];
	case TermKind::AND_NOT: return vars[t.a] & (~vars[t.b]);
	case TermKind::CONJ3:   return vars[t.a] & vars[t.b] & vars[t.c];
	case TermKind::CONJ4:   return vars[t.a] & vars[t.b] & vars[t.c] & vars[t.d];
	}
	return std::nullopt;
}

enum class CandidateKind {
	CONST,
	VAR,
	UNARY,         // ~x, -x
	VAR_CONST,     // x op c
	BIN,           // x op y
	BIN_XOR_CONST, // (x op y) ^ k
	NOT_BIN,       // ~(x op y)
	AND_NOT,       // x & ~y
	OR_NOT,        // x | ~y
	NARY_BIN,      // x0 op x1 op x2 [op x3]
	LINEAR         // k + sum coeff_i * term_i
};

struct Candidate {
	CandidateKind kind = CandidateKind::CONST;
	OpCode opc = CPUI_COPY;
	size_t a = 0;
	size_t b = 0;
	size_t c = 0;
	size_t d = 0;
	uint8_t arity = 0;
	uint64_t k = 0;
	std::array<LinearTerm, kMaxLinearTerms> terms{};
	uint8_t num_terms = 0;
	int cost = 1;
};

int coeffSortRank(uint64_t ci, uint64_t mask)
{
	if (ci == 1)
		return 0;
	if (ci != mask)
		return 1;
	return 2;
}

bool normalizeAndScoreLinear(Candidate &cand, uint64_t mask)
{
	cand.k &= mask;
	// Merge duplicate basis terms and drop zeros.
	uint8_t out_n = 0;
	for (uint8_t i = 0; i < cand.num_terms; ++i) {
		LinearTerm t = cand.terms[i];
		t.coeff &= mask;
		if (t.coeff == 0)
			continue;
		bool merged = false;
		for (uint8_t j = 0; j < out_n; ++j) {
			if (cand.terms[j].sameBasis(t)) {
				cand.terms[j].coeff = (cand.terms[j].coeff + t.coeff) & mask;
				merged = true;
				break;
			}
		}
		if (!merged) {
			if (out_n >= kMaxLinearTerms)
				return false;
			cand.terms[out_n++] = t;
		}
	}
	// Compact after any cancellations.
	uint8_t compact_n = 0;
	for (uint8_t i = 0; i < out_n; ++i) {
		if (cand.terms[i].coeff != 0)
			cand.terms[compact_n++] = cand.terms[i];
	}
	cand.num_terms = compact_n;

	// Order terms so +1 comes first, then non-(-1) scaled terms, then -1 terms
	// (minimizing emitted INT_2COMP ops by folding -1 into INT_SUB).
	std::sort(cand.terms.begin(), cand.terms.begin() + cand.num_terms,
		[mask](const LinearTerm &lhs, const LinearTerm &rhs) {
			int lr = coeffSortRank(lhs.coeff, mask);
			int rr = coeffSortRank(rhs.coeff, mask);
			if (lr != rr)
				return lr < rr;
			if (lhs.kind != rhs.kind)
				return static_cast<uint8_t>(lhs.kind) < static_cast<uint8_t>(rhs.kind);
			if (lhs.a != rhs.a) return lhs.a < rhs.a;
			if (lhs.b != rhs.b) return lhs.b < rhs.b;
			if (lhs.c != rhs.c) return lhs.c < rhs.c;
			if (lhs.d != rhs.d) return lhs.d < rhs.d;
			return lhs.coeff < rhs.coeff;
		});

	const bool has_k = (cand.k != 0);
	if (cand.num_terms == 0) {
		cand.cost = 0;
		return true;
	}

	int build_ops = 0;
	bool all_neg1 = true;
	for (uint8_t i = 0; i < cand.num_terms; ++i) {
		build_ops += termBuildCost(cand.terms[i]);
		if (cand.terms[i].coeff != mask)
			all_neg1 = false;
	}

	if (cand.num_terms == 1 && cand.terms[0].coeff == 1 && !has_k) {
		cand.cost = build_ops;
		return true;
	}

	if (all_neg1 && has_k) {
		// k - t0 - t1 - ... -> exactly num_terms INT_SUB ops.
		cand.cost = build_ops + static_cast<int>(cand.num_terms);
		return true;
	}

	int combine_ops = 0;
	for (uint8_t i = 0; i < cand.num_terms; ++i) {
		const uint64_t ci = cand.terms[i].coeff;
		if (i == 0) {
			if (ci == mask)
				combine_ops += 1; // INT_2COMP
			else if (ci != 1)
				combine_ops += 1; // INT_MULT
		} else {
			if (ci != 1 && ci != mask)
				combine_ops += 1; // INT_MULT
			combine_ops += 1; // INT_ADD or INT_SUB
		}
	}
	if (has_k)
		combine_ops += 1; // final INT_ADD
	cand.cost = build_ops + combine_ops;
	return true;
}

bool linearEquals(const Candidate &lhs, const Candidate &rhs)
{
	if (lhs.kind != CandidateKind::LINEAR || rhs.kind != CandidateKind::LINEAR)
		return false;
	if (lhs.k != rhs.k || lhs.num_terms != rhs.num_terms)
		return false;
	for (uint8_t i = 0; i < lhs.num_terms; ++i) {
		if (!(lhs.terms[i] == rhs.terms[i]))
			return false;
	}
	return true;
}

uint64_t evalCandidate(const Candidate &cand, const std::array<uint64_t, kMaxLeaves> &v, uint64_t mask)
{
	switch (cand.kind) {
	case CandidateKind::CONST:
		return cand.k & mask;
	case CandidateKind::VAR:
		return v[cand.a] & mask;
	case CandidateKind::UNARY:
		if (cand.opc == CPUI_INT_NEGATE)
			return (~v[cand.a]) & mask;
		return (0 - v[cand.a]) & mask;
	case CandidateKind::VAR_CONST: {
		uint64_t x = v[cand.a] & mask;
		uint64_t kk = cand.k & mask;
		switch (cand.opc) {
		case CPUI_INT_ADD:  return (x + kk) & mask;
		case CPUI_INT_XOR:  return (x ^ kk) & mask;
		case CPUI_INT_AND:  return (x & kk) & mask;
		case CPUI_INT_OR:   return (x | kk) & mask;
		case CPUI_INT_MULT: return (x * kk) & mask;
		default: return 0;
		}
	}
	case CandidateKind::BIN: {
		uint64_t x = v[cand.a] & mask;
		uint64_t y = v[cand.b] & mask;
		switch (cand.opc) {
		case CPUI_INT_ADD:  return (x + y) & mask;
		case CPUI_INT_SUB:  return (x - y) & mask;
		case CPUI_INT_XOR:  return (x ^ y) & mask;
		case CPUI_INT_AND:  return (x & y) & mask;
		case CPUI_INT_OR:   return (x | y) & mask;
		case CPUI_INT_MULT: return (x * y) & mask;
		default: return 0;
		}
	}
	case CandidateKind::BIN_XOR_CONST: {
		uint64_t x = v[cand.a] & mask;
		uint64_t y = v[cand.b] & mask;
		uint64_t inner = 0;
		switch (cand.opc) {
		case CPUI_INT_XOR: inner = x ^ y; break;
		case CPUI_INT_AND: inner = x & y; break;
		case CPUI_INT_OR:  inner = x | y; break;
		case CPUI_INT_ADD: inner = x + y; break;
		default: return 0;
		}
		return (inner ^ cand.k) & mask;
	}
	case CandidateKind::NOT_BIN: {
		uint64_t x = v[cand.a] & mask;
		uint64_t y = v[cand.b] & mask;
		switch (cand.opc) {
		case CPUI_INT_ADD: return (~(x + y)) & mask;
		case CPUI_INT_XOR: return (~(x ^ y)) & mask;
		case CPUI_INT_AND: return (~(x & y)) & mask;
		case CPUI_INT_OR:  return (~(x | y)) & mask;
		default: return 0;
		}
	}
	case CandidateKind::AND_NOT:
		return (v[cand.a] & (~v[cand.b])) & mask;
	case CandidateKind::OR_NOT:
		return (v[cand.a] | (~v[cand.b])) & mask;
	case CandidateKind::NARY_BIN: {
		uint64_t x = v[cand.a] & mask;
		uint64_t y = v[cand.b] & mask;
		uint64_t z = v[cand.c] & mask;
		uint64_t w = (cand.arity >= 4) ? (v[cand.d] & mask) : 0;
		switch (cand.opc) {
		case CPUI_INT_XOR:
			return ((cand.arity >= 4) ? (x ^ y ^ z ^ w) : (x ^ y ^ z)) & mask;
		case CPUI_INT_AND:
			return ((cand.arity >= 4) ? (x & y & z & w) : (x & y & z)) & mask;
		case CPUI_INT_OR:
			return ((cand.arity >= 4) ? (x | y | z | w) : (x | y | z)) & mask;
		default: return 0;
		}
	}
	case CandidateKind::LINEAR: {
		uint64_t acc = cand.k & mask;
		for (uint8_t i = 0; i < cand.num_terms; ++i) {
			uint64_t tv = evalTerm(cand.terms[i], v, mask);
			acc = (acc + (cand.terms[i].coeff * tv)) & mask;
		}
		return acc;
	}
	}
	return 0;
}

std::optional<z3::expr> candidateToZ3(
	const Candidate &cand,
	z3::context &ctx,
	const std::vector<z3::expr> &vars,
	unsigned bits,
	uint64_t mask)
{
	auto bv = [&](uint64_t val) { return ctx.bv_val(val & mask, bits); };
	switch (cand.kind) {
	case CandidateKind::CONST:
		return bv(cand.k);
	case CandidateKind::VAR:
		return vars[cand.a];
	case CandidateKind::UNARY:
		if (cand.opc == CPUI_INT_NEGATE)
			return ~vars[cand.a];
		if (cand.opc == CPUI_INT_2COMP)
			return -vars[cand.a];
		return std::nullopt;
	case CandidateKind::VAR_CONST:
		switch (cand.opc) {
		case CPUI_INT_ADD:  return vars[cand.a] + bv(cand.k);
		case CPUI_INT_XOR:  return vars[cand.a] ^ bv(cand.k);
		case CPUI_INT_AND:  return vars[cand.a] & bv(cand.k);
		case CPUI_INT_OR:   return vars[cand.a] | bv(cand.k);
		case CPUI_INT_MULT: return vars[cand.a] * bv(cand.k);
		default: return std::nullopt;
		}
	case CandidateKind::BIN:
		switch (cand.opc) {
		case CPUI_INT_ADD:  return vars[cand.a] + vars[cand.b];
		case CPUI_INT_SUB:  return vars[cand.a] - vars[cand.b];
		case CPUI_INT_XOR:  return vars[cand.a] ^ vars[cand.b];
		case CPUI_INT_AND:  return vars[cand.a] & vars[cand.b];
		case CPUI_INT_OR:   return vars[cand.a] | vars[cand.b];
		case CPUI_INT_MULT: return vars[cand.a] * vars[cand.b];
		default: return std::nullopt;
		}
	case CandidateKind::BIN_XOR_CONST:
		switch (cand.opc) {
		case CPUI_INT_XOR: return (vars[cand.a] ^ vars[cand.b]) ^ bv(cand.k);
		case CPUI_INT_AND: return (vars[cand.a] & vars[cand.b]) ^ bv(cand.k);
		case CPUI_INT_OR:  return (vars[cand.a] | vars[cand.b]) ^ bv(cand.k);
		case CPUI_INT_ADD: return (vars[cand.a] + vars[cand.b]) ^ bv(cand.k);
		default: return std::nullopt;
		}
	case CandidateKind::NOT_BIN:
		switch (cand.opc) {
		case CPUI_INT_ADD: return ~(vars[cand.a] + vars[cand.b]);
		case CPUI_INT_XOR: return ~(vars[cand.a] ^ vars[cand.b]);
		case CPUI_INT_AND: return ~(vars[cand.a] & vars[cand.b]);
		case CPUI_INT_OR:  return ~(vars[cand.a] | vars[cand.b]);
		default: return std::nullopt;
		}
	case CandidateKind::AND_NOT:
		return vars[cand.a] & (~vars[cand.b]);
	case CandidateKind::OR_NOT:
		return vars[cand.a] | (~vars[cand.b]);
	case CandidateKind::NARY_BIN:
		switch (cand.opc) {
		case CPUI_INT_XOR:
			return (cand.arity >= 4)
				? (vars[cand.a] ^ vars[cand.b] ^ vars[cand.c] ^ vars[cand.d])
				: (vars[cand.a] ^ vars[cand.b] ^ vars[cand.c]);
		case CPUI_INT_AND:
			return (cand.arity >= 4)
				? (vars[cand.a] & vars[cand.b] & vars[cand.c] & vars[cand.d])
				: (vars[cand.a] & vars[cand.b] & vars[cand.c]);
		case CPUI_INT_OR:
			return (cand.arity >= 4)
				? (vars[cand.a] | vars[cand.b] | vars[cand.c] | vars[cand.d])
				: (vars[cand.a] | vars[cand.b] | vars[cand.c]);
		default: return std::nullopt;
		}
	case CandidateKind::LINEAR: {
		z3::expr acc = bv(cand.k);
		for (uint8_t i = 0; i < cand.num_terms; ++i) {
			uint64_t ci = cand.terms[i].coeff & mask;
			if (ci == 0)
				continue;
			auto te = termToZ3(cand.terms[i], vars);
			if (!te)
				return std::nullopt;
			z3::expr term = (ci == 1) ? *te : ((ci == mask) ? -(*te) : (bv(ci) * (*te)));
			acc = acc + term;
		}
		return acc;
	}
	}
	return std::nullopt;
}

// Sound algebraic minterm ring lowering over Z / 2^w Z:
// Any pure-bitwise expression B(x_0, ..., x_{n-1}) over leaves and uniform constants
// {0, ~0} equals the arithmetic sum of disjoint minterms M_S (with M_0 = -1 - sum_{S>=1} M_S).
// Treating M_1 .. M_{2^n - 1} as unconstrained bitvector variables in Z3's polynomial ring
// normalizer (som=true, flat=true) gives a strictly sound one-sided equivalence proof:
// if E_hat(m) - G_hat(m) simplifies to literal 0 for all m, then E(x) == G(x) for all x.
// This proves 8/16/32/64-bit linear AND bilinear/polynomial MBAs in microseconds without
// bit-blasting multipliers, falling back to qfbv whenever minterm cancellation is insufficient.

uint16_t leafTruthTable(size_t leaf_idx, size_t ncorners)
{
	uint16_t tt = 0;
	for (size_t s = 0; s < ncorners; ++s) {
		if ((s >> leaf_idx) & 1U)
			tt = static_cast<uint16_t>(tt | (uint16_t(1) << s));
	}
	return tt;
}

bool evalPureBitwiseTT(
	const Varnode *vn,
	const SubtreeInfo &info,
	int4 root_size,
	size_t ncorners,
	uint64_t mask,
	int depth,
	std::unordered_set<const Varnode *> &active,
	std::unordered_map<const Varnode *, std::optional<uint16_t>> &memo,
	uint16_t &out_tt)
{
	if (!vn || vn->getSize() != root_size)
		return false;
	auto mit = memo.find(vn);
	if (mit != memo.end()) {
		if (!mit->second)
			return false;
		out_tt = *mit->second;
		return true;
	}
	if (depth > kMaxTreeDepth)
		return false;

	const uint16_t all_mask = static_cast<uint16_t>((uint32_t(1) << ncorners) - 1);
	if (vn->isConstant()) {
		const uint64_t cv = vn->getOffset() & mask;
		if (cv == 0) {
			out_tt = 0;
			memo.emplace(vn, out_tt);
			return true;
		}
		if (cv == mask) {
			out_tt = all_mask;
			memo.emplace(vn, out_tt);
			return true;
		}
		memo.emplace(vn, std::nullopt);
		return false;
	}
	auto lit = info.leaf_index.find(vn);
	if (lit != info.leaf_index.end()) {
		out_tt = leafTruthTable(lit->second, ncorners);
		memo.emplace(vn, out_tt);
		return true;
	}
	if (!vn->isWritten()) {
		memo.emplace(vn, std::nullopt);
		return false;
	}
	const PcodeOp *def = vn->getDef();
	if (!validateOpInvariants(vn, def)) {
		memo.emplace(vn, std::nullopt);
		return false;
	}
	ActiveGuard<const Varnode *> guard(active, vn);
	if (!guard.owned)
		return false;

	uint16_t ta = 0, tb = 0;
	switch (def->code()) {
	case CPUI_COPY:
	case CPUI_CAST:
		if (!evalPureBitwiseTT(def->getIn(0), info, root_size, ncorners, mask, depth + 1, active, memo, ta)) {
			memo.emplace(vn, std::nullopt);
			return false;
		}
		out_tt = ta;
		memo.emplace(vn, out_tt);
		return true;
	case CPUI_INT_NEGATE:
		if (!evalPureBitwiseTT(def->getIn(0), info, root_size, ncorners, mask, depth + 1, active, memo, ta)) {
			memo.emplace(vn, std::nullopt);
			return false;
		}
		out_tt = static_cast<uint16_t>((~ta) & all_mask);
		memo.emplace(vn, out_tt);
		return true;
	case CPUI_INT_AND:
	case CPUI_INT_OR:
	case CPUI_INT_XOR:
		if (!evalPureBitwiseTT(def->getIn(0), info, root_size, ncorners, mask, depth + 1, active, memo, ta) ||
			!evalPureBitwiseTT(def->getIn(1), info, root_size, ncorners, mask, depth + 1, active, memo, tb)) {
			memo.emplace(vn, std::nullopt);
			return false;
		}
		if (def->code() == CPUI_INT_AND)
			out_tt = static_cast<uint16_t>(ta & tb);
		else if (def->code() == CPUI_INT_OR)
			out_tt = static_cast<uint16_t>(ta | tb);
		else
			out_tt = static_cast<uint16_t>(ta ^ tb);
		memo.emplace(vn, out_tt);
		return true;
	default:
		memo.emplace(vn, std::nullopt);
		return false;
	}
}

std::pair<z3::expr, int> mintermExprFromTT(
	uint16_t tt,
	z3::context &ctx,
	const std::vector<z3::expr> &m_vars,
	size_t ncorners,
	unsigned bits,
	uint64_t mask)
{
	const uint16_t all_mask = static_cast<uint16_t>((uint32_t(1) << ncorners) - 1);
	if (tt == 0)
		return { ctx.bv_val(0, bits), 0 };
	if (tt == all_mask)
		return { ctx.bv_val(mask, bits), 0 };

	const bool invert = (tt & 1U) != 0;
	std::optional<z3::expr> sum;
	for (size_t s = 1; s < ncorners; ++s) {
		const bool bit_set = ((tt >> s) & 1U) != 0;
		if (bit_set != invert) {
			sum = sum ? (*sum + m_vars[s]) : m_vars[s];
		}
	}
	if (!invert)
		return { sum ? *sum : ctx.bv_val(0, bits), 1 };
	return { sum ? (ctx.bv_val(mask, bits) - *sum) : ctx.bv_val(mask, bits), 1 };
}

std::optional<std::pair<z3::expr, int>> buildRingZ3Expr(
	const Varnode *vn,
	const SubtreeInfo &info,
	z3::context &ctx,
	const std::vector<z3::expr> &m_vars,
	int4 root_size,
	size_t ncorners,
	unsigned bits,
	uint64_t mask,
	int max_deg,
	int depth,
	std::unordered_set<const Varnode *> &active,
	std::unordered_map<const Varnode *, std::optional<uint16_t>> &tt_memo,
	std::unordered_map<const Varnode *, std::pair<z3::expr, int>> &ring_memo)
{
	if (!vn || vn->getSize() != root_size)
		return std::nullopt;
	auto mit = ring_memo.find(vn);
	if (mit != ring_memo.end())
		return mit->second;
	if (depth > kMaxTreeDepth)
		return std::nullopt;

	if (vn->isConstant()) {
		std::pair<z3::expr, int> res{ ctx.bv_val(vn->getOffset() & mask, bits), 0 };
		ring_memo.emplace(vn, res);
		return res;
	}

	// If this entire subtree is pure-bitwise, replace it with its exact minterm sum.
	{
		std::unordered_set<const Varnode *> tt_active;
		uint16_t tt = 0;
		if (evalPureBitwiseTT(vn, info, root_size, ncorners, mask, 0, tt_active, tt_memo, tt)) {
			auto res = mintermExprFromTT(tt, ctx, m_vars, ncorners, bits, mask);
			ring_memo.emplace(vn, res);
			return res;
		}
	}

	if (!vn->isWritten())
		return std::nullopt;
	const PcodeOp *def = vn->getDef();
	if (!validateOpInvariants(vn, def))
		return std::nullopt;

	ActiveGuard<const Varnode *> guard(active, vn);
	if (!guard.owned)
		return std::nullopt;

	auto rec = [&](const Varnode *in) {
		return buildRingZ3Expr(in, info, ctx, m_vars, root_size, ncorners, bits, mask,
			max_deg, depth + 1, active, tt_memo, ring_memo);
	};

	std::optional<std::pair<z3::expr, int>> res;
	switch (def->code()) {
	case CPUI_COPY:
	case CPUI_CAST:
		res = rec(def->getIn(0));
		break;
	case CPUI_INT_2COMP: {
		auto a = rec(def->getIn(0));
		if (!a)
			return std::nullopt;
		res.emplace(-a->first, a->second);
		break;
	}
	case CPUI_INT_NEGATE: {
		auto a = rec(def->getIn(0));
		if (!a)
			return std::nullopt;
		res.emplace(ctx.bv_val(mask, bits) - a->first, a->second);
		break;
	}
	case CPUI_INT_ADD:
	case CPUI_INT_SUB: {
		auto a = rec(def->getIn(0));
		auto b = rec(def->getIn(1));
		if (!a || !b)
			return std::nullopt;
		z3::expr e = (def->code() == CPUI_INT_ADD) ? (a->first + b->first) : (a->first - b->first);
		res.emplace(e, std::max(a->second, b->second));
		break;
	}
	case CPUI_INT_MULT: {
		auto a = rec(def->getIn(0));
		auto b = rec(def->getIn(1));
		if (!a || !b)
			return std::nullopt;
		const int deg = a->second + b->second;
		if (deg > max_deg)
			return std::nullopt;
		res.emplace(a->first * b->first, deg);
		break;
	}
	case CPUI_INT_LEFT: {
		if (!def->getIn(1)->isConstant())
			return std::nullopt;
		auto a = rec(def->getIn(0));
		if (!a)
			return std::nullopt;
		const uint64_t sh = def->getIn(1)->getOffset() & maskForBytes(def->getIn(1)->getSize());
		if (sh >= bits) {
			res.emplace(ctx.bv_val(0, bits), 0);
		} else {
			res.emplace(a->first * ctx.bv_val(uint64_t(1) << sh, bits), a->second);
		}
		break;
	}
	default:
		return std::nullopt;
	}

	if (!res)
		return std::nullopt;
	ring_memo.emplace(vn, *res);
	return res;
}

std::optional<z3::expr> termToRingZ3(
	const LinearTerm &t,
	z3::context &ctx,
	const std::vector<z3::expr> &m_vars,
	size_t ncorners,
	unsigned bits,
	uint64_t mask)
{
	const uint16_t all_mask = static_cast<uint16_t>((uint32_t(1) << ncorners) - 1);
	auto vt = [&](size_t idx) { return leafTruthTable(idx, ncorners); };
	auto fromTT = [&](uint16_t tt) { return mintermExprFromTT(tt, ctx, m_vars, ncorners, bits, mask).first; };
	switch (t.kind) {
	case TermKind::VAR:     return fromTT(vt(t.a));
	case TermKind::AND:     return fromTT(static_cast<uint16_t>(vt(t.a) & vt(t.b)));
	case TermKind::OR:      return fromTT(static_cast<uint16_t>(vt(t.a) | vt(t.b)));
	case TermKind::XOR:     return fromTT(static_cast<uint16_t>(vt(t.a) ^ vt(t.b)));
	case TermKind::MULT:    return fromTT(vt(t.a)) * fromTT(vt(t.b));
	case TermKind::AND_NOT: return fromTT(static_cast<uint16_t>(vt(t.a) & (~vt(t.b) & all_mask)));
	case TermKind::CONJ3:   return fromTT(static_cast<uint16_t>(vt(t.a) & vt(t.b) & vt(t.c)));
	case TermKind::CONJ4:   return fromTT(static_cast<uint16_t>(vt(t.a) & vt(t.b) & vt(t.c) & vt(t.d)));
	}
	return std::nullopt;
}

std::optional<z3::expr> candidateToRingZ3(
	const Candidate &cand,
	z3::context &ctx,
	const std::vector<z3::expr> &m_vars,
	size_t ncorners,
	unsigned bits,
	uint64_t mask)
{
	const uint16_t all_mask = static_cast<uint16_t>((uint32_t(1) << ncorners) - 1);
	auto bv = [&](uint64_t val) { return ctx.bv_val(val & mask, bits); };
	auto vt = [&](size_t idx) { return leafTruthTable(idx, ncorners); };
	auto fromTT = [&](uint16_t tt) { return mintermExprFromTT(tt, ctx, m_vars, ncorners, bits, mask).first; };

	switch (cand.kind) {
	case CandidateKind::CONST:
		return bv(cand.k);
	case CandidateKind::VAR:
		return fromTT(vt(cand.a));
	case CandidateKind::UNARY:
		if (cand.opc == CPUI_INT_NEGATE)
			return bv(mask) - fromTT(vt(cand.a));
		if (cand.opc == CPUI_INT_2COMP)
			return -fromTT(vt(cand.a));
		return std::nullopt;
	case CandidateKind::VAR_CONST: {
		const uint64_t kk = cand.k & mask;
		switch (cand.opc) {
		case CPUI_INT_ADD:  return fromTT(vt(cand.a)) + bv(kk);
		case CPUI_INT_MULT: return fromTT(vt(cand.a)) * bv(kk);
		case CPUI_INT_XOR:
			if (kk == 0) return fromTT(vt(cand.a));
			if (kk == mask) return bv(mask) - fromTT(vt(cand.a));
			return std::nullopt;
		case CPUI_INT_AND:
			if (kk == 0) return bv(0);
			if (kk == mask) return fromTT(vt(cand.a));
			return std::nullopt;
		case CPUI_INT_OR:
			if (kk == 0) return fromTT(vt(cand.a));
			if (kk == mask) return bv(mask);
			return std::nullopt;
		default:
			return std::nullopt;
		}
	}
	case CandidateKind::BIN:
		switch (cand.opc) {
		case CPUI_INT_ADD:  return fromTT(vt(cand.a)) + fromTT(vt(cand.b));
		case CPUI_INT_SUB:  return fromTT(vt(cand.a)) - fromTT(vt(cand.b));
		case CPUI_INT_MULT: return fromTT(vt(cand.a)) * fromTT(vt(cand.b));
		case CPUI_INT_AND:  return fromTT(static_cast<uint16_t>(vt(cand.a) & vt(cand.b)));
		case CPUI_INT_OR:   return fromTT(static_cast<uint16_t>(vt(cand.a) | vt(cand.b)));
		case CPUI_INT_XOR:  return fromTT(static_cast<uint16_t>(vt(cand.a) ^ vt(cand.b)));
		default: return std::nullopt;
		}
	case CandidateKind::BIN_XOR_CONST:
		return std::nullopt;
	case CandidateKind::NOT_BIN:
		switch (cand.opc) {
		case CPUI_INT_ADD: return bv(mask) - (fromTT(vt(cand.a)) + fromTT(vt(cand.b)));
		case CPUI_INT_XOR: return bv(mask) - fromTT(static_cast<uint16_t>(vt(cand.a) ^ vt(cand.b)));
		case CPUI_INT_AND: return bv(mask) - fromTT(static_cast<uint16_t>(vt(cand.a) & vt(cand.b)));
		case CPUI_INT_OR:  return bv(mask) - fromTT(static_cast<uint16_t>(vt(cand.a) | vt(cand.b)));
		default: return std::nullopt;
		}
	case CandidateKind::AND_NOT:
		return fromTT(static_cast<uint16_t>(vt(cand.a) & (~vt(cand.b) & all_mask)));
	case CandidateKind::OR_NOT:
		return fromTT(static_cast<uint16_t>(vt(cand.a) | (~vt(cand.b) & all_mask)));
	case CandidateKind::NARY_BIN: {
		uint16_t ta = vt(cand.a), tb = vt(cand.b), tc = vt(cand.c);
		uint16_t td = (cand.arity >= 4) ? vt(cand.d) : 0;
		switch (cand.opc) {
		case CPUI_INT_XOR:
			return fromTT(static_cast<uint16_t>((cand.arity >= 4) ? (ta ^ tb ^ tc ^ td) : (ta ^ tb ^ tc)));
		case CPUI_INT_AND:
			return fromTT(static_cast<uint16_t>((cand.arity >= 4) ? (ta & tb & tc & td) : (ta & tb & tc)));
		case CPUI_INT_OR:
			return fromTT(static_cast<uint16_t>((cand.arity >= 4) ? (ta | tb | tc | td) : (ta | tb | tc)));
		default:
			return std::nullopt;
		}
	}
	case CandidateKind::LINEAR: {
		z3::expr acc = bv(cand.k);
		for (uint8_t i = 0; i < cand.num_terms; ++i) {
			uint64_t ci = cand.terms[i].coeff & mask;
			if (ci == 0)
				continue;
			auto te = termToRingZ3(cand.terms[i], ctx, m_vars, ncorners, bits, mask);
			if (!te)
				return std::nullopt;
			z3::expr term = (ci == 1) ? *te : ((ci == mask) ? -(*te) : (bv(ci) * (*te)));
			acc = acc + term;
		}
		return acc;
	}
	}
	return std::nullopt;
}

std::array<uint64_t, kMaxLeaves> cornerInput(size_t mask_bits, size_t nleaves)
{
	std::array<uint64_t, kMaxLeaves> v = { 0, 0, 0, 0 };
	for (size_t i = 0; i < nleaves; ++i)
		v[i] = ((mask_bits >> i) & 1U) ? 1ULL : 0ULL;
	return v;
}

void addIfMatchesAll(
	const Candidate &cand,
	size_t nleaves,
	const std::array<uint64_t, kMaxCorners> &corners,
	const std::array<uint64_t, kNumSamples> &targets,
	uint64_t mask,
	int max_cost,
	std::vector<Candidate> &out)
{
	if (cand.cost >= max_cost)
		return;
	const size_t ncorners = size_t(1) << nleaves;
	for (size_t m = 0; m < ncorners; ++m) {
		if (evalCandidate(cand, cornerInput(m, nleaves), mask) != corners[m])
			return;
	}
	for (size_t s = 0; s < kNumSamples; ++s) {
		if (evalCandidate(cand, kSampleInputs[s], mask) != targets[s])
			return;
	}
	if (cand.kind == CandidateKind::LINEAR) {
		for (const Candidate &prev : out) {
			if (linearEquals(prev, cand))
				return;
		}
	}
	out.push_back(cand);
}

void tryAddLinear(
	Candidate cand,
	size_t nleaves,
	const std::array<uint64_t, kMaxCorners> &corners,
	const std::array<uint64_t, kNumSamples> &targets,
	uint64_t mask,
	int max_cost,
	std::vector<Candidate> &out)
{
	cand.kind = CandidateKind::LINEAR;
	if (!normalizeAndScoreLinear(cand, mask))
		return;
	if (cand.num_terms == 0)
		return; // Already covered by CandidateKind::CONST
	if (cand.num_terms == 1 && cand.terms[0].kind == TermKind::VAR &&
		(cand.k == 0 || cand.terms[0].coeff == 1))
		return; // Already covered by VAR / UNARY / VAR_CONST
	if (cand.num_terms == 1 && cand.k == 0 && cand.terms[0].coeff == 1 &&
		(cand.terms[0].kind == TermKind::AND || cand.terms[0].kind == TermKind::OR ||
			cand.terms[0].kind == TermKind::XOR || cand.terms[0].kind == TermKind::MULT ||
			cand.terms[0].kind == TermKind::AND_NOT))
		return; // Already covered by BIN / AND_NOT
	addIfMatchesAll(cand, nleaves, corners, targets, mask, max_cost, out);
}

void synthesizeFromMobius(
	size_t nleaves,
	int4 sz,
	const std::array<uint64_t, kMaxCorners> &corners,
	const std::array<uint64_t, kNumSamples> &targets,
	uint64_t mask,
	int orig_cost,
	std::vector<Candidate> &matches)
{
	const size_t ncorners = size_t(1) << nleaves;
	const uint64_t signbit = signBitForBytes(sz);

	// Exact Mobius / Zhegalkin transform over Z / 2^w Z on Boolean corners {0, 1}^n:
	// alpha[S] = sum_{T subseteq S} (-1)^(|S|-|T|) * f(T)  (mod 2^w).
	std::array<uint64_t, kMaxCorners> alpha{};
	for (size_t m = 0; m < ncorners; ++m)
		alpha[m] = corners[m] & mask;
	for (size_t bit = 0; bit < nleaves; ++bit) {
		const size_t step = size_t(1) << bit;
		for (size_t m = 0; m < ncorners; ++m) {
			if (m & step)
				alpha[m] = (alpha[m] - alpha[m ^ step]) & mask;
		}
	}

	bool has_higher_deg = false; // popcount >= 3
	struct PairCoeff {
		uint8_t i;
		uint8_t j;
		uint64_t c;
	};
	std::vector<PairCoeff> active_pairs;
	size_t nonzero_conj = 0;

	for (size_t m = 1; m < ncorners; ++m) {
		if (alpha[m] == 0)
			continue;
		nonzero_conj++;
		uint8_t bits[kMaxLeaves] = {};
		size_t pop = 0;
		for (size_t b = 0; b < nleaves; ++b) {
			if (m & (size_t(1) << b))
				bits[pop++] = static_cast<uint8_t>(b);
		}
		if (pop == 2) {
			active_pairs.push_back({ bits[0], bits[1], alpha[m] });
		} else if (pop >= 3) {
			has_higher_deg = true;
		}
	}

	auto makeBaseSingletons = [&](const std::array<uint64_t, kMaxLeaves> &sing, uint64_t k_val) {
		Candidate c;
		c.kind = CandidateKind::LINEAR;
		c.k = k_val & mask;
		for (size_t i = 0; i < nleaves; ++i) {
			if (sing[i] != 0 && c.num_terms < kMaxLinearTerms)
				c.terms[c.num_terms++] = { TermKind::VAR, static_cast<uint8_t>(i), 0, 0, 0, sing[i] };
		}
		return c;
	};

	std::array<uint64_t, kMaxLeaves> singletons = { 0, 0, 0, 0 };
	for (size_t i = 0; i < nleaves; ++i)
		singletons[i] = alpha[size_t(1) << i];

	// (a) Direct conjunction normal form (covers pure affine, -(x&y), (x&y)+k, (x&y&z)+w, etc.)
	if (nonzero_conj > 0 && nonzero_conj <= kMaxLinearTerms) {
		Candidate conj;
		conj.kind = CandidateKind::LINEAR;
		conj.k = alpha[0];
		for (size_t m = 1; m < ncorners; ++m) {
			if (alpha[m] == 0)
				continue;
			uint8_t bits[kMaxLeaves] = {};
			size_t pop = 0;
			for (size_t b = 0; b < nleaves; ++b) {
				if (m & (size_t(1) << b))
					bits[pop++] = static_cast<uint8_t>(b);
			}
			LinearTerm t;
			t.coeff = alpha[m];
			if (pop == 1) {
				t.kind = TermKind::VAR;
				t.a = bits[0];
			} else if (pop == 2) {
				t.kind = TermKind::AND;
				t.a = bits[0];
				t.b = bits[1];
			} else if (pop == 3) {
				t.kind = TermKind::CONJ3;
				t.a = bits[0];
				t.b = bits[1];
				t.c = bits[2];
			} else {
				t.kind = TermKind::CONJ4;
				t.a = bits[0];
				t.b = bits[1];
				t.c = bits[2];
				t.d = bits[3];
			}
			conj.terms[conj.num_terms++] = t;
		}
		tryAddLinear(conj, nleaves, corners, targets, mask, orig_cost, matches);
	}

	if (has_higher_deg || active_pairs.empty())
		return;

	// (b) Bilinear / multilinear polynomial synthesis:
	//     k + sum c_i * x_i + sum c_{ij} * (x_i * x_j)  (mod 2^w).
	//     Covers e.g. (x&y)*(x|y) + (x&~y)*(~x&y) -> x*y and 3*x*y + 2*x - y + 5.
	{
		Candidate poly = makeBaseSingletons(singletons, alpha[0]);
		bool ok = true;
		for (const PairCoeff &pc : active_pairs) {
			if (poly.num_terms >= kMaxLinearTerms) {
				ok = false;
				break;
			}
			poly.terms[poly.num_terms++] = { TermKind::MULT, pc.i, pc.j, 0, 0, pc.c };
		}
		if (ok)
			tryAddLinear(poly, nleaves, corners, targets, mask, orig_cost, matches);
	}

	// (c) Pairwise bitwise basis conversions (OR, XOR, AND_NOT, symmetric AND+OR / AND+XOR / OR+XOR).
	if (active_pairs.size() == 1) {
		const uint8_t pi = active_pairs[0].i;
		const uint8_t pj = active_pairs[0].j;
		const uint64_t cij = active_pairs[0].c;

		// OR basis: x&y = x + y - (x|y)
		{
			auto s = singletons;
			s[pi] = (s[pi] + cij) & mask;
			s[pj] = (s[pj] + cij) & mask;
			Candidate c = makeBaseSingletons(s, alpha[0]);
			if (c.num_terms < kMaxLinearTerms) {
				c.terms[c.num_terms++] = { TermKind::OR, pi, pj, 0, 0, (0 - cij) & mask };
				tryAddLinear(c, nleaves, corners, targets, mask, orig_cost, matches);
			}
		}

		// XOR basis (when cij is even): 2h*(x&y) = h*x + h*y - h*(x^y) for both half-roots h1, h2
		if ((cij & 1ULL) == 0) {
			const uint64_t h1 = (cij >> 1) & mask;
			const uint64_t h2 = (h1 | signbit) & mask;
			for (uint64_t h : { h1, h2 }) {
				auto s = singletons;
				s[pi] = (s[pi] + h) & mask;
				s[pj] = (s[pj] + h) & mask;
				Candidate c = makeBaseSingletons(s, alpha[0]);
				if (c.num_terms < kMaxLinearTerms) {
					c.terms[c.num_terms++] = { TermKind::XOR, pi, pj, 0, 0, (0 - h) & mask };
					tryAddLinear(c, nleaves, corners, targets, mask, orig_cost, matches);
				}
			}
		}

		// AND_NOT(pi, pj): x&y = x - (x & ~y)
		{
			auto s = singletons;
			s[pi] = (s[pi] + cij) & mask;
			Candidate c = makeBaseSingletons(s, alpha[0]);
			if (c.num_terms < kMaxLinearTerms) {
				c.terms[c.num_terms++] = { TermKind::AND_NOT, pi, pj, 0, 0, (0 - cij) & mask };
				tryAddLinear(c, nleaves, corners, targets, mask, orig_cost, matches);
			}
		}

		// AND_NOT(pj, pi): x&y = y - (y & ~x)
		{
			auto s = singletons;
			s[pj] = (s[pj] + cij) & mask;
			Candidate c = makeBaseSingletons(s, alpha[0]);
			if (c.num_terms < kMaxLinearTerms) {
				c.terms[c.num_terms++] = { TermKind::AND_NOT, pj, pi, 0, 0, (0 - cij) & mask };
				tryAddLinear(c, nleaves, corners, targets, mask, orig_cost, matches);
			}
		}

		// Symmetric 2-term bases when s[pi] == s[pj] != 0:
		// a*(x&y) + b*(x|y), a*(x&y) + b*(x^y), a*(x|y) + b*(x^y).
		if (singletons[pi] == singletons[pj] && singletons[pi] != 0) {
			const uint64_t bval = singletons[pi];
			auto s = singletons;
			s[pi] = 0;
			s[pj] = 0;

			// AND + OR: (b + cij)*(x&y) + b*(x|y)
			{
				Candidate c = makeBaseSingletons(s, alpha[0]);
				uint64_t a_coeff = (bval + cij) & mask;
				if (static_cast<size_t>(c.num_terms) + 2 <= kMaxLinearTerms) {
					if (a_coeff != 0)
						c.terms[c.num_terms++] = { TermKind::AND, pi, pj, 0, 0, a_coeff };
					c.terms[c.num_terms++] = { TermKind::OR, pi, pj, 0, 0, bval };
					tryAddLinear(c, nleaves, corners, targets, mask, orig_cost, matches);
				}
			}
			// AND + XOR: (2*b + cij)*(x&y) + b*(x^y)
			{
				Candidate c = makeBaseSingletons(s, alpha[0]);
				uint64_t a_coeff = (2 * bval + cij) & mask;
				if (static_cast<size_t>(c.num_terms) + 2 <= kMaxLinearTerms) {
					if (a_coeff != 0)
						c.terms[c.num_terms++] = { TermKind::AND, pi, pj, 0, 0, a_coeff };
					c.terms[c.num_terms++] = { TermKind::XOR, pi, pj, 0, 0, bval };
					tryAddLinear(c, nleaves, corners, targets, mask, orig_cost, matches);
				}
			}
			// OR + XOR: (s - b')*(x|y) + b'*(x^y) where b' = -s - cij
			{
				Candidate c = makeBaseSingletons(s, alpha[0]);
				uint64_t xor_c = (0 - bval - cij) & mask;
				uint64_t or_c = (bval - xor_c) & mask;
				if (static_cast<size_t>(c.num_terms) + 2 <= kMaxLinearTerms) {
					if (or_c != 0)
						c.terms[c.num_terms++] = { TermKind::OR, pi, pj, 0, 0, or_c };
					if (xor_c != 0)
						c.terms[c.num_terms++] = { TermKind::XOR, pi, pj, 0, 0, xor_c };
					tryAddLinear(c, nleaves, corners, targets, mask, orig_cost, matches);
				}
			}
		}
	} else {
		// Multiple active pairs (e.g. (x | y) + (z ^ w)): greedily pick per-pair basis
		// that minimizes remaining non-zero singletons and build cost.
		auto s = singletons;
		std::vector<LinearTerm> chosen;
		chosen.reserve(active_pairs.size());
		for (const PairCoeff &pc : active_pairs) {
			auto scoreOpt = [&](uint64_t di, uint64_t dj, const LinearTerm &t) {
				uint64_t ni = (s[pc.i] + di) & mask;
				uint64_t nj = (s[pc.j] + dj) & mask;
				int sc = termBuildCost(t);
				if (ni != 0)
					sc += (ni == 1 || ni == mask) ? 1 : 2;
				if (nj != 0)
					sc += (nj == 1 || nj == mask) ? 1 : 2;
				if (t.coeff != 1 && t.coeff != mask)
					sc += 1;
				return sc;
			};

			LinearTerm best_t = { TermKind::AND, pc.i, pc.j, 0, 0, pc.c };
			uint64_t best_di = 0, best_dj = 0;
			int best_sc = scoreOpt(0, 0, best_t);

			auto consider = [&](TermKind tk, uint8_t ta, uint8_t tb, uint64_t tc, uint64_t di, uint64_t dj) {
				LinearTerm t = { tk, ta, tb, 0, 0, tc & mask };
				int sc = scoreOpt(di, dj, t);
				if (sc < best_sc) {
					best_sc = sc;
					best_t = t;
					best_di = di;
					best_dj = dj;
				}
			};

			consider(TermKind::OR, pc.i, pc.j, 0 - pc.c, pc.c, pc.c);
			if ((pc.c & 1ULL) == 0) {
				const uint64_t h1 = (pc.c >> 1) & mask;
				const uint64_t h2 = (h1 | signbit) & mask;
				consider(TermKind::XOR, pc.i, pc.j, 0 - h1, h1, h1);
				consider(TermKind::XOR, pc.i, pc.j, 0 - h2, h2, h2);
			}
			consider(TermKind::AND_NOT, pc.i, pc.j, 0 - pc.c, pc.c, 0);
			consider(TermKind::AND_NOT, pc.j, pc.i, 0 - pc.c, 0, pc.c);

			s[pc.i] = (s[pc.i] + best_di) & mask;
			s[pc.j] = (s[pc.j] + best_dj) & mask;
			chosen.push_back(best_t);
		}
		Candidate c = makeBaseSingletons(s, alpha[0]);
		bool ok = true;
		for (const LinearTerm &t : chosen) {
			if (c.num_terms >= kMaxLinearTerms) {
				ok = false;
				break;
			}
			c.terms[c.num_terms++] = t;
		}
		if (ok)
			tryAddLinear(c, nleaves, corners, targets, mask, orig_cost, matches);
	}
}

std::vector<Candidate> generateMatchingCandidates(
	size_t nleaves,
	int4 sz,
	const std::array<uint64_t, kMaxCorners> &corners,
	const std::array<uint64_t, kNumSamples> &targets,
	uint64_t mask,
	int orig_cost)
{
	std::vector<Candidate> matches;

	// 1. Constant
	{
		Candidate c;
		c.kind = CandidateKind::CONST;
		c.k = corners[0] & mask;
		c.cost = 0;
		addIfMatchesAll(c, nleaves, corners, targets, mask, orig_cost, matches);
	}

	// 2. Single variable / unary / variable-with-constant
	for (size_t i = 0; i < nleaves; ++i) {
		Candidate v;
		v.kind = CandidateKind::VAR;
		v.a = i;
		v.cost = 0;
		addIfMatchesAll(v, nleaves, corners, targets, mask, orig_cost, matches);

		for (OpCode opc : { CPUI_INT_NEGATE, CPUI_INT_2COMP }) {
			Candidate u;
			u.kind = CandidateKind::UNARY;
			u.opc = opc;
			u.a = i;
			u.cost = 1;
			addIfMatchesAll(u, nleaves, corners, targets, mask, orig_cost, matches);
		}

		// Derive constants from corner 0 (all-zeros), corner (1<<i) (unit e_i),
		// and sample i (all-ones on leaf i).
		uint64_t k_add = corners[0] & mask;
		uint64_t k_xor = corners[0] & mask;
		uint64_t k_or = corners[0] & mask;
		uint64_t k_and = targets[i] & mask;
		uint64_t k_mul = (corners[size_t(1) << i] - corners[0]) & mask;
		for (auto [opc, kval] : std::array<std::pair<OpCode, uint64_t>, 5>{{
			{ CPUI_INT_ADD, k_add },
			{ CPUI_INT_XOR, k_xor },
			{ CPUI_INT_OR, k_or },
			{ CPUI_INT_AND, k_and },
			{ CPUI_INT_MULT, k_mul },
		}}) {
			Candidate vc;
			vc.kind = CandidateKind::VAR_CONST;
			vc.opc = opc;
			vc.a = i;
			vc.k = kval;
			vc.cost = 1;
			addIfMatchesAll(vc, nleaves, corners, targets, mask, orig_cost, matches);
		}
	}

	// 3. Binary ops over pairs of leaves
	if (nleaves >= 2) {
		for (size_t i = 0; i < nleaves; ++i) {
			for (size_t j = 0; j < nleaves; ++j) {
				if (i == j)
					continue;
				for (OpCode opc : { CPUI_INT_ADD, CPUI_INT_SUB, CPUI_INT_XOR, CPUI_INT_AND, CPUI_INT_OR, CPUI_INT_MULT }) {
					if (j < i && opc != CPUI_INT_SUB)
						continue;
					Candidate b;
					b.kind = CandidateKind::BIN;
					b.opc = opc;
					b.a = i;
					b.b = j;
					b.cost = 1;
					addIfMatchesAll(b, nleaves, corners, targets, mask, orig_cost, matches);
				}
				if (i < j) {
					if ((corners[0] & mask) != 0) {
						for (OpCode opc : { CPUI_INT_XOR, CPUI_INT_AND, CPUI_INT_OR, CPUI_INT_ADD }) {
							Candidate bxc;
							bxc.kind = CandidateKind::BIN_XOR_CONST;
							bxc.opc = opc;
							bxc.a = i;
							bxc.b = j;
							bxc.k = corners[0] & mask;
							bxc.cost = 2;
							addIfMatchesAll(bxc, nleaves, corners, targets, mask, orig_cost, matches);
						}
					}
					for (OpCode opc : { CPUI_INT_ADD, CPUI_INT_XOR, CPUI_INT_AND, CPUI_INT_OR }) {
						Candidate nb;
						nb.kind = CandidateKind::NOT_BIN;
						nb.opc = opc;
						nb.a = i;
						nb.b = j;
						nb.cost = 2;
						addIfMatchesAll(nb, nleaves, corners, targets, mask, orig_cost, matches);
					}
				}
				Candidate an;
				an.kind = CandidateKind::AND_NOT;
				an.a = i;
				an.b = j;
				an.cost = 2;
				addIfMatchesAll(an, nleaves, corners, targets, mask, orig_cost, matches);

				Candidate on;
				on.kind = CandidateKind::OR_NOT;
				on.a = i;
				on.b = j;
				on.cost = 2;
				addIfMatchesAll(on, nleaves, corners, targets, mask, orig_cost, matches);
			}
		}
	}

	// 4. 3-way and 4-way associative bitwise ops
	if (nleaves >= 3) {
		for (size_t i = 0; i < nleaves; ++i) {
			for (size_t j = i + 1; j < nleaves; ++j) {
				for (size_t l = j + 1; l < nleaves; ++l) {
					for (OpCode opc : { CPUI_INT_XOR, CPUI_INT_AND, CPUI_INT_OR }) {
						Candidate t;
						t.kind = CandidateKind::NARY_BIN;
						t.opc = opc;
						t.a = i;
						t.b = j;
						t.c = l;
						t.arity = 3;
						t.cost = 2;
						addIfMatchesAll(t, nleaves, corners, targets, mask, orig_cost, matches);
					}
				}
			}
		}
	}
	if (nleaves == 4) {
		for (OpCode opc : { CPUI_INT_XOR, CPUI_INT_AND, CPUI_INT_OR }) {
			Candidate q;
			q.kind = CandidateKind::NARY_BIN;
			q.opc = opc;
			q.a = 0;
			q.b = 1;
			q.c = 2;
			q.d = 3;
			q.arity = 4;
			q.cost = 3;
			addIfMatchesAll(q, nleaves, corners, targets, mask, orig_cost, matches);
		}
	}

	// 5. Exact Boolean-corner Mobius linear MBA & bilinear/multilinear polynomial synthesis
	synthesizeFromMobius(nleaves, sz, corners, targets, mask, orig_cost, matches);

	std::stable_sort(matches.begin(), matches.end(), [](const Candidate &lhs, const Candidate &rhs) {
		return lhs.cost < rhs.cost;
	});
	return matches;
}

Varnode *emitOpBefore(Funcdata &data, PcodeOp *follow, OpCode opc, int4 sz, Varnode *in0, Varnode *in1 = nullptr)
{
	PcodeOp *nop = data.newOp(in1 ? 2 : 1, follow->getAddr());
	data.opSetOpcode(nop, opc);
	Varnode *out = data.newUniqueOut(sz, nop);
	data.opSetInput(nop, in0, 0);
	if (in1)
		data.opSetInput(nop, in1, 1);
	data.opInsertBefore(nop, follow);
	return out;
}

void rewriteWithCopy(Funcdata &data, PcodeOp *op, Varnode *val)
{
	while (op->numInput() > 1)
		data.opRemoveInput(op, op->numInput() - 1);
	data.opSetOpcode(op, CPUI_COPY);
	data.opSetInput(op, val, 0);
}

void rewriteWithUnary(Funcdata &data, PcodeOp *op, OpCode opc, Varnode *in0)
{
	while (op->numInput() > 1)
		data.opRemoveInput(op, op->numInput() - 1);
	data.opSetOpcode(op, opc);
	data.opSetInput(op, in0, 0);
}

void rewriteWithBinary(Funcdata &data, PcodeOp *op, OpCode opc, Varnode *in0, Varnode *in1)
{
	while (op->numInput() > 2)
		data.opRemoveInput(op, op->numInput() - 1);
	while (op->numInput() < 2)
		data.opInsertInput(op, in1, op->numInput());
	data.opSetOpcode(op, opc);
	data.opSetInput(op, in0, 0);
	data.opSetInput(op, in1, 1);
}

Varnode *emitTermBefore(
	Funcdata &data,
	PcodeOp *op,
	const LinearTerm &t,
	const std::vector<Varnode *> &leaves,
	int4 sz)
{
	switch (t.kind) {
	case TermKind::VAR:
		return leaves[t.a];
	case TermKind::AND:
		return emitOpBefore(data, op, CPUI_INT_AND, sz, leaves[t.a], leaves[t.b]);
	case TermKind::OR:
		return emitOpBefore(data, op, CPUI_INT_OR, sz, leaves[t.a], leaves[t.b]);
	case TermKind::XOR:
		return emitOpBefore(data, op, CPUI_INT_XOR, sz, leaves[t.a], leaves[t.b]);
	case TermKind::MULT:
		return emitOpBefore(data, op, CPUI_INT_MULT, sz, leaves[t.a], leaves[t.b]);
	case TermKind::AND_NOT: {
		Varnode *nb = emitOpBefore(data, op, CPUI_INT_NEGATE, sz, leaves[t.b]);
		return emitOpBefore(data, op, CPUI_INT_AND, sz, leaves[t.a], nb);
	}
	case TermKind::CONJ3: {
		Varnode *ab = emitOpBefore(data, op, CPUI_INT_AND, sz, leaves[t.a], leaves[t.b]);
		return emitOpBefore(data, op, CPUI_INT_AND, sz, ab, leaves[t.c]);
	}
	case TermKind::CONJ4: {
		Varnode *ab = emitOpBefore(data, op, CPUI_INT_AND, sz, leaves[t.a], leaves[t.b]);
		Varnode *abc = emitOpBefore(data, op, CPUI_INT_AND, sz, ab, leaves[t.c]);
		return emitOpBefore(data, op, CPUI_INT_AND, sz, abc, leaves[t.d]);
	}
	}
	return leaves[0];
}

void rewriteWithTermDirectly(
	Funcdata &data,
	PcodeOp *op,
	const LinearTerm &t,
	const std::vector<Varnode *> &leaves,
	int4 sz)
{
	switch (t.kind) {
	case TermKind::VAR:
		rewriteWithCopy(data, op, leaves[t.a]);
		return;
	case TermKind::AND:
		rewriteWithBinary(data, op, CPUI_INT_AND, leaves[t.a], leaves[t.b]);
		return;
	case TermKind::OR:
		rewriteWithBinary(data, op, CPUI_INT_OR, leaves[t.a], leaves[t.b]);
		return;
	case TermKind::XOR:
		rewriteWithBinary(data, op, CPUI_INT_XOR, leaves[t.a], leaves[t.b]);
		return;
	case TermKind::MULT:
		rewriteWithBinary(data, op, CPUI_INT_MULT, leaves[t.a], leaves[t.b]);
		return;
	case TermKind::AND_NOT: {
		Varnode *nb = emitOpBefore(data, op, CPUI_INT_NEGATE, sz, leaves[t.b]);
		rewriteWithBinary(data, op, CPUI_INT_AND, leaves[t.a], nb);
		return;
	}
	case TermKind::CONJ3: {
		Varnode *ab = emitOpBefore(data, op, CPUI_INT_AND, sz, leaves[t.a], leaves[t.b]);
		rewriteWithBinary(data, op, CPUI_INT_AND, ab, leaves[t.c]);
		return;
	}
	case TermKind::CONJ4: {
		Varnode *ab = emitOpBefore(data, op, CPUI_INT_AND, sz, leaves[t.a], leaves[t.b]);
		Varnode *abc = emitOpBefore(data, op, CPUI_INT_AND, sz, ab, leaves[t.c]);
		rewriteWithBinary(data, op, CPUI_INT_AND, abc, leaves[t.d]);
		return;
	}
	}
}

void materializeCandidate(Funcdata &data, PcodeOp *op, const Candidate &cand, const std::vector<Varnode *> &leaves, uint64_t mask)
{
	const int4 sz = op->getOut()->getSize();
	switch (cand.kind) {
	case CandidateKind::CONST:
		rewriteWithCopy(data, op, data.newConstant(sz, cand.k & mask));
		return;
	case CandidateKind::VAR:
		rewriteWithCopy(data, op, leaves[cand.a]);
		return;
	case CandidateKind::UNARY:
		rewriteWithUnary(data, op, cand.opc, leaves[cand.a]);
		return;
	case CandidateKind::VAR_CONST:
		rewriteWithBinary(data, op, cand.opc, leaves[cand.a], data.newConstant(sz, cand.k & mask));
		return;
	case CandidateKind::BIN:
		rewriteWithBinary(data, op, cand.opc, leaves[cand.a], leaves[cand.b]);
		return;
	case CandidateKind::BIN_XOR_CONST: {
		Varnode *tmp = emitOpBefore(data, op, cand.opc, sz, leaves[cand.a], leaves[cand.b]);
		rewriteWithBinary(data, op, CPUI_INT_XOR, tmp, data.newConstant(sz, cand.k & mask));
		return;
	}
	case CandidateKind::NOT_BIN: {
		Varnode *tmp = emitOpBefore(data, op, cand.opc, sz, leaves[cand.a], leaves[cand.b]);
		rewriteWithUnary(data, op, CPUI_INT_NEGATE, tmp);
		return;
	}
	case CandidateKind::AND_NOT: {
		Varnode *nb = emitOpBefore(data, op, CPUI_INT_NEGATE, sz, leaves[cand.b]);
		rewriteWithBinary(data, op, CPUI_INT_AND, leaves[cand.a], nb);
		return;
	}
	case CandidateKind::OR_NOT: {
		Varnode *nb = emitOpBefore(data, op, CPUI_INT_NEGATE, sz, leaves[cand.b]);
		rewriteWithBinary(data, op, CPUI_INT_OR, leaves[cand.a], nb);
		return;
	}
	case CandidateKind::NARY_BIN: {
		Varnode *tmp = emitOpBefore(data, op, cand.opc, sz, leaves[cand.a], leaves[cand.b]);
		if (cand.arity >= 4) {
			tmp = emitOpBefore(data, op, cand.opc, sz, tmp, leaves[cand.c]);
			rewriteWithBinary(data, op, cand.opc, tmp, leaves[cand.d]);
		} else {
			rewriteWithBinary(data, op, cand.opc, tmp, leaves[cand.c]);
		}
		return;
	}
	case CandidateKind::LINEAR: {
		const uint64_t kval = cand.k & mask;
		const bool has_k = (kval != 0);
		if (cand.num_terms == 0) {
			rewriteWithCopy(data, op, data.newConstant(sz, kval));
			return;
		}
		if (cand.num_terms == 1 && (cand.terms[0].coeff & mask) == 1 && !has_k) {
			rewriteWithTermDirectly(data, op, cand.terms[0], leaves, sz);
			return;
		}

		auto emitStep = [&](bool is_last, OpCode opc, Varnode *in0, Varnode *in1) -> Varnode * {
			if (is_last) {
				if (in1)
					rewriteWithBinary(data, op, opc, in0, in1);
				else
					rewriteWithUnary(data, op, opc, in0);
				return op->getOut();
			}
			return emitOpBefore(data, op, opc, sz, in0, in1);
		};

		bool all_neg1 = true;
		for (uint8_t i = 0; i < cand.num_terms; ++i) {
			if ((cand.terms[i].coeff & mask) != mask) {
				all_neg1 = false;
				break;
			}
		}

		if (all_neg1 && has_k) {
			Varnode *acc = data.newConstant(sz, kval);
			for (uint8_t i = 0; i < cand.num_terms; ++i) {
				Varnode *tv = emitTermBefore(data, op, cand.terms[i], leaves, sz);
				acc = emitStep(i + 1 == cand.num_terms, CPUI_INT_SUB, acc, tv);
			}
			return;
		}

		Varnode *acc = nullptr;
		for (uint8_t i = 0; i < cand.num_terms; ++i) {
			const bool is_final = (!has_k) && (i + 1 == cand.num_terms);
			const uint64_t ci = cand.terms[i].coeff & mask;
			Varnode *tv = emitTermBefore(data, op, cand.terms[i], leaves, sz);
			if (!acc) {
				if (ci == 1) {
					acc = tv;
				} else if (ci == mask) {
					acc = emitStep(is_final, CPUI_INT_2COMP, tv, nullptr);
				} else {
					acc = emitStep(is_final, CPUI_INT_MULT, tv, data.newConstant(sz, ci));
				}
			} else {
				if (ci == 1) {
					acc = emitStep(is_final, CPUI_INT_ADD, acc, tv);
				} else if (ci == mask) {
					acc = emitStep(is_final, CPUI_INT_SUB, acc, tv);
				} else {
					Varnode *prod = emitOpBefore(data, op, CPUI_INT_MULT, sz, tv, data.newConstant(sz, ci));
					acc = emitStep(is_final, CPUI_INT_ADD, acc, prod);
				}
			}
		}
		if (has_k) {
			rewriteWithBinary(data, op, CPUI_INT_ADD, acc, data.newConstant(sz, kval));
		}
		return;
	}
	}
}

} // namespace

int4 ActionDeobfZ3Mba::apply(Funcdata &data)
{
	if (queries_used >= kMaxZ3QueriesPerFunc || data.isJumptableRecoveryOn())
		return 0;

	std::vector<PcodeOp *> worklist;
	std::unordered_set<const PcodeOp *> queued;
	for (auto it = data.beginOpAlive(); it != data.endOpAlive(); ++it) {
		PcodeOp *op = *it;
		if (!op || !isMbaRootOp(op->code()))
			continue;
		BlockBasic *bb = op->getParent();
		if (!bb || (bb->sizeIn() == 0 && !bb->isEntryPoint()))
			continue;
		Varnode *out = op->getOut();
		if (!out || out->hasNoDescend() || !isSupportedWidth(out->getSize()))
			continue;
		// Prefer maximal roots: skip if single same-block MBA parent will encompass us.
		PcodeOp *lone = out->loneDescend();
		if (lone && lone->getParent() == bb &&
			isMbaRootOp(lone->code()) && lone->getOut() &&
			lone->getOut()->getSize() == out->getSize())
			continue;
		if (queued.insert(op).second)
			worklist.push_back(op);
	}

	if (worklist.empty())
		return 0;

	auto enqueueChildren = [&](PcodeOp *parent_op) {
		if (!parent_op || !parent_op->getOut())
			return;
		const int4 parent_sz = parent_op->getOut()->getSize();
		BlockBasic *parent_bb = parent_op->getParent();
		for (int4 i = 0; i < parent_op->numInput(); ++i) {
			Varnode *in = parent_op->getIn(i);
			if (!in || !in->isWritten() || in->getSize() != parent_sz)
				continue;
			PcodeOp *child = in->getDef();
			if (child && !child->isDead() && child->getParent() == parent_bb &&
				isMbaRootOp(child->code()) && queued.insert(child).second) {
				worklist.push_back(child);
			}
		}
	};

	try {
		std::unique_ptr<z3::context> ctx;

		for (size_t wi = 0; wi < worklist.size(); ++wi) {
			if (queries_used >= kMaxZ3QueriesPerFunc)
				break;
			PcodeOp *op = worklist[wi];
			if (!op || op->isDead() || !op->getOut())
				continue;
			BlockBasic *bb = op->getParent();
			if (!bb || (bb->sizeIn() == 0 && !bb->isEntryPoint()))
				continue;
			Varnode *root = op->getOut();
			if (root->hasNoDescend() || !isSupportedWidth(root->getSize()))
				continue;

			const int4 sz = root->getSize();
			const unsigned bits = static_cast<unsigned>(sz * 8);
			const uint64_t mask = maskForBytes(sz);

			SubtreeInfo info;
			std::unordered_set<const PcodeOp *> collect_active;
			if (!collectSubtree(root, sz, 0, info, collect_active)) {
				// Oversized or unsupported maximal root: fall back top-down to MBA children.
				enqueueChildren(op);
				continue;
			}
			if (info.op_count < kMinTreeOps || info.leaves.empty())
				continue;

			const uint64_t subtree_hash = computeSubtreeHash(root, info);
			auto fit = failed_roots.find(op);
			if (fit != failed_roots.end() && fit->second == subtree_hash)
				continue;

			// Evaluate on the 2^n Boolean corners {0, 1}^n plus full-width samples.
			const size_t nleaves = info.leaves.size();
			const size_t ncorners = size_t(1) << nleaves;
			std::array<uint64_t, kMaxCorners> corners{};
			std::array<uint64_t, kNumSamples> targets{};
			bool eval_ok = true;

			for (size_t m = 0; m < ncorners; ++m) {
				std::unordered_set<const Varnode *> eval_active;
				std::unordered_map<const Varnode *, uint64_t> eval_memo;
				if (!evalConcrete(root, info, cornerInput(m, nleaves), 0, eval_active, eval_memo, corners[m])) {
					eval_ok = false;
					break;
				}
			}
			if (eval_ok) {
				for (size_t s = 0; s < kNumSamples; ++s) {
					std::unordered_set<const Varnode *> eval_active;
					std::unordered_map<const Varnode *, uint64_t> eval_memo;
					if (!evalConcrete(root, info, kSampleInputs[s], 0, eval_active, eval_memo, targets[s])) {
						eval_ok = false;
						break;
					}
				}
			}
			if (!eval_ok) {
				failed_roots[op] = subtree_hash;
				enqueueChildren(op);
				continue;
			}

			std::vector<Candidate> matching =
				generateMatchingCandidates(nleaves, sz, corners, targets, mask, info.op_count);
			if (matching.empty()) {
				failed_roots[op] = subtree_hash;
				enqueueChildren(op);
				continue;
			}

			bool simplified = false;
			try {
				if (!ctx)
					ctx = std::make_unique<z3::context>();

				// Stage 1: prepare optional sound algebraic minterm ring lowering over Z / 2^w Z.
				std::vector<z3::expr> m_vars;
				std::optional<std::pair<z3::expr, int>> orig_ring;
				{
					m_vars.reserve(ncorners);
					m_vars.push_back(ctx->bv_val(0, bits));
					for (size_t s = 1; s < ncorners; ++s)
						m_vars.push_back(ctx->bv_const(("m" + std::to_string(s)).c_str(), bits));
					const int max_deg = (nleaves <= 3) ? 3 : 2;
					std::unordered_set<const Varnode *> ring_active;
					std::unordered_map<const Varnode *, std::optional<uint16_t>> tt_memo;
					std::unordered_map<const Varnode *, std::pair<z3::expr, int>> ring_memo;
					orig_ring = buildRingZ3Expr(root, info, *ctx, m_vars, sz, ncorners, bits, mask,
						max_deg, 0, ring_active, tt_memo, ring_memo);
				}

				z3::params som_params(*ctx);
				som_params.set("som", true);
				som_params.set("flat", true);
				const z3::expr zero_bv = ctx->bv_val(0, bits);

				// Lazily build full bitvector AST and qfbv tactic only if Stage 2 is needed.
				std::vector<z3::expr> leaf_vars;
				std::optional<z3::expr> orig_expr;
				bool built_bv = false;
				std::optional<z3::tactic> qfbv;
				z3::params qfbv_params(*ctx);
				qfbv_params.set("timeout", kZ3TimeoutMs);

				for (const Candidate &cand : matching) {
					if (queries_used >= kMaxZ3QueriesPerFunc)
						break;
					queries_used++;

					// Stage 1: fast sound ring identity check via Z3 som+flat simplifier.
					if (orig_ring) {
						std::optional<z3::expr> cand_ring =
							candidateToRingZ3(cand, *ctx, m_vars, ncorners, bits, mask);
						if (cand_ring) {
							z3::expr diff = (orig_ring->first - *cand_ring).simplify(som_params);
							if (z3::eq(diff, zero_bv)) {
								materializeCandidate(data, op, cand, info.leaves, mask);
								failed_roots.erase(op);
								count += 1;
								simplified = true;
								break;
							}
						}
					}

					// Stage 2: general non-incremental qfbv SMT equivalence proof.
					if (!built_bv) {
						built_bv = true;
						leaf_vars.reserve(nleaves);
						for (size_t i = 0; i < nleaves; ++i)
							leaf_vars.push_back(ctx->bv_const(("v" + std::to_string(i)).c_str(), bits));
						std::unordered_set<const Varnode *> z3_active;
						std::unordered_map<const Varnode *, z3::expr> z3_memo;
						orig_expr = buildZ3Expr(root, info, *ctx, leaf_vars, 0, z3_active, z3_memo);
						if (orig_expr)
							qfbv.emplace(*ctx, "qfbv");
					}
					if (!orig_expr || !qfbv)
						continue;

					std::optional<z3::expr> cand_expr =
						candidateToZ3(cand, *ctx, leaf_vars, bits, mask);
					if (!cand_expr)
						continue;

					z3::solver solver = qfbv->mk_solver();
					solver.set(qfbv_params);
					solver.add(*orig_expr != *cand_expr);
					if (solver.check() == z3::unsat) {
						materializeCandidate(data, op, cand, info.leaves, mask);
						failed_roots.erase(op);
						count += 1;
						simplified = true;
						break;
					}
				}
			} catch (const z3::exception &) {
				simplified = false;
			}

			if (!simplified) {
				if (queries_used < kMaxZ3QueriesPerFunc)
					failed_roots[op] = subtree_hash;
				enqueueChildren(op);
			}
		}
	} catch (const z3::exception &) {
		return 0;
	}

	return 0;
}

#endif // RZ_GHIDRA_ENABLE_Z3

} // namespace rz_ghidra_deobf
