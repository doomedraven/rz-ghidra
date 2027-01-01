// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

#include "DeobfZ3Mba.h"

#include <op.hh>
#include <varnode.hh>

#ifdef RZ_GHIDRA_ENABLE_Z3
#include <z3++.h>
#endif

#include <algorithm>
#include <array>
#include <memory>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace ghidra;

namespace rz_ghidra_deobf {

#ifndef RZ_GHIDRA_ENABLE_Z3

int4 ActionDeobfZ3Mba::apply(Funcdata &data)
{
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
constexpr size_t kMaxLeaves = 3;
constexpr size_t kNumSamples = 11;

constexpr std::array<std::array<uint64_t, 3>, kNumSamples> kSampleInputs = {{
	{ 0x0000000000000000ULL, 0x0000000000000000ULL, 0x0000000000000000ULL }, // 0: zero
	{ 0x0000000000000001ULL, 0x0000000000000000ULL, 0x0000000000000000ULL }, // 1: e0
	{ 0x0000000000000000ULL, 0x0000000000000001ULL, 0x0000000000000000ULL }, // 2: e1
	{ 0x0000000000000000ULL, 0x0000000000000000ULL, 0x0000000000000001ULL }, // 3: e2
	{ 0xffffffffffffffffULL, 0x0000000000000000ULL, 0x0000000000000000ULL }, // 4: all-ones v0
	{ 0x0000000000000000ULL, 0xffffffffffffffffULL, 0x0000000000000000ULL }, // 5: all-ones v1
	{ 0x0000000000000000ULL, 0x0000000000000000ULL, 0xffffffffffffffffULL }, // 6: all-ones v2
	{ 0xffffffffffffffffULL, 0x5555555555555555ULL, 0xaaaaaaaaaaaaaaaaULL },
	{ 0x123456789abcdef0ULL, 0xfedcba9876543210ULL, 0x0f0f0f0f0f0f0f0fULL },
	{ 0x8000000080000000ULL, 0x7fffffff7fffffffULL, 0xdeadbeefcafebabeULL },
	{ 0x3141592653589793ULL, 0x2718281828459045ULL, 0x1337c0de42424242ULL },
}};

uint64_t maskForBytes(int4 size)
{
	if (size <= 0 || size >= 8)
		return ~uint64_t(0);
	return (uint64_t(1) << (size * 8)) - 1;
}

int64_t signExtendBytes(uint64_t val, int4 size)
{
	if (size <= 0 || size >= 8)
		return static_cast<int64_t>(val);
	uint64_t mask = maskForBytes(size);
	uint64_t signbit = uint64_t(1) << (size * 8 - 1);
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
		return true;
	default:
		return false;
	}
}

bool isSupportedWidth(int4 sz)
{
	return sz == 1 || sz == 2 || sz == 4 || sz == 8;
}

struct SubtreeInfo {
	std::vector<Varnode *> leaves;
	std::unordered_map<const Varnode *, size_t> leaf_index;
	std::unordered_map<const PcodeOp *, bool> visited_ops;
	int op_count = 0;
};

bool collectSubtree(Varnode *vn, int4 root_size, int depth, SubtreeInfo &info)
{
	if (!vn || depth > kMaxTreeDepth)
		return false;
	if (!isSupportedWidth(vn->getSize()))
		return false;
	if (vn->isConstant())
		return true;

	bool treat_as_leaf = !vn->isWritten();
	PcodeOp *def = treat_as_leaf ? nullptr : vn->getDef();
	if (!treat_as_leaf && (!def || !isSupportedTreeOp(def->code())))
		treat_as_leaf = true;
	if (!treat_as_leaf && def->code() == CPUI_SUBPIECE && !def->getIn(1)->isConstant())
		treat_as_leaf = true;
	// Stop at width-changing boundaries (e.g. SUBPIECE(rdi_8, 0) for 32-bit args on x86-64)
	// so the root-width value itself becomes a clean symbolic leaf.
	if (!treat_as_leaf && vn->getSize() == root_size &&
		(def->code() == CPUI_SUBPIECE || def->code() == CPUI_INT_ZEXT || def->code() == CPUI_INT_SEXT) &&
		def->getIn(0)->getSize() != root_size)
		treat_as_leaf = true;

	if (treat_as_leaf) {
		if (vn->getSize() != root_size || vn->isFree())
			return false;
		if (info.leaf_index.find(vn) == info.leaf_index.end()) {
			if (info.leaves.size() >= kMaxLeaves)
				return false;
			info.leaf_index[vn] = info.leaves.size();
			info.leaves.push_back(vn);
		}
		return true;
	}

	if (info.visited_ops.find(def) != info.visited_ops.end())
		return true;
	if (info.op_count >= kMaxTreeOps)
		return false;
	info.visited_ops[def] = true;
	if (def->code() != CPUI_COPY && def->code() != CPUI_CAST)
		info.op_count += 1;

	const int4 nin = (def->code() == CPUI_SUBPIECE) ? 1 : def->numInput();
	for (int4 i = 0; i < nin; ++i) {
		if (!collectSubtree(def->getIn(i), root_size, depth + 1, info))
			return false;
	}
	return true;
}

bool evalConcrete(
	const Varnode *vn,
	const SubtreeInfo &info,
	const std::array<uint64_t, 3> &vals,
	int depth,
	std::unordered_map<const Varnode *, uint64_t> &memo,
	uint64_t &out)
{
	if (!vn || depth > kMaxTreeDepth)
		return false;
	auto mit = memo.find(vn);
	if (mit != memo.end()) {
		out = mit->second;
		return true;
	}
	const int4 sz = vn->getSize();
	const uint64_t mask = maskForBytes(sz);
	if (vn->isConstant()) {
		out = vn->getOffset() & mask;
		memo.emplace(vn, out);
		return true;
	}
	auto lit = info.leaf_index.find(vn);
	if (lit != info.leaf_index.end()) {
		out = vals[lit->second] & mask;
		memo.emplace(vn, out);
		return true;
	}
	if (!vn->isWritten())
		return false;
	const PcodeOp *def = vn->getDef();
	if (!def)
		return false;

	uint64_t a = 0, b = 0;
	switch (def->code()) {
	case CPUI_COPY:
	case CPUI_CAST:
	case CPUI_INT_ZEXT:
		if (!evalConcrete(def->getIn(0), info, vals, depth + 1, memo, a))
			return false;
		out = a & mask;
		memo.emplace(vn, out);
		return true;
	case CPUI_INT_SEXT:
		if (!evalConcrete(def->getIn(0), info, vals, depth + 1, memo, a))
			return false;
		out = static_cast<uint64_t>(signExtendBytes(a, def->getIn(0)->getSize())) & mask;
		memo.emplace(vn, out);
		return true;
	case CPUI_SUBPIECE: {
		if (!evalConcrete(def->getIn(0), info, vals, depth + 1, memo, a))
			return false;
		uint64_t shift_bytes = def->getIn(1)->getOffset();
		out = (shift_bytes >= 8) ? 0 : ((a >> (shift_bytes * 8)) & mask);
		memo.emplace(vn, out);
		return true;
	}
	case CPUI_INT_NEGATE:
		if (!evalConcrete(def->getIn(0), info, vals, depth + 1, memo, a))
			return false;
		out = (~a) & mask;
		memo.emplace(vn, out);
		return true;
	case CPUI_INT_2COMP:
		if (!evalConcrete(def->getIn(0), info, vals, depth + 1, memo, a))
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
		if (!evalConcrete(def->getIn(0), info, vals, depth + 1, memo, a) ||
			!evalConcrete(def->getIn(1), info, vals, depth + 1, memo, b))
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
			int64_t sa = signExtendBytes(a, sz);
			if (b >= bits)
				out = (sa < 0) ? mask : 0;
			else
				out = static_cast<uint64_t>(sa >> b) & mask;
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

z3::expr buildZ3Expr(
	const Varnode *vn,
	const SubtreeInfo &info,
	z3::context &ctx,
	const std::vector<z3::expr> &leaf_vars,
	std::unordered_map<const Varnode *, z3::expr> &memo)
{
	auto mit = memo.find(vn);
	if (mit != memo.end())
		return mit->second;

	const unsigned bits = static_cast<unsigned>(vn->getSize() * 8);
	if (vn->isConstant()) {
		z3::expr e = ctx.bv_val(static_cast<uint64_t>(vn->getOffset() & maskForBytes(vn->getSize())), bits);
		memo.emplace(vn, e);
		return e;
	}
	auto lit = info.leaf_index.find(vn);
	if (lit != info.leaf_index.end()) {
		memo.emplace(vn, leaf_vars[lit->second]);
		return leaf_vars[lit->second];
	}

	const PcodeOp *def = vn->getDef();
	auto get = [&](const Varnode *in) -> z3::expr {
		return buildZ3Expr(in, info, ctx, leaf_vars, memo);
	};

	z3::expr res = ctx.bv_val(0, bits);
	switch (def->code()) {
	case CPUI_COPY:
	case CPUI_CAST:
		res = get(def->getIn(0));
		break;
	case CPUI_INT_ZEXT: {
		z3::expr a = get(def->getIn(0));
		unsigned in_bits = static_cast<unsigned>(def->getIn(0)->getSize() * 8);
		res = (bits > in_bits) ? z3::zext(a, bits - in_bits) : a.extract(bits - 1, 0);
		break;
	}
	case CPUI_INT_SEXT: {
		z3::expr a = get(def->getIn(0));
		unsigned in_bits = static_cast<unsigned>(def->getIn(0)->getSize() * 8);
		res = (bits > in_bits) ? z3::sext(a, bits - in_bits) : a.extract(bits - 1, 0);
		break;
	}
	case CPUI_SUBPIECE: {
		z3::expr a = get(def->getIn(0));
		unsigned lo = static_cast<unsigned>(def->getIn(1)->getOffset() * 8);
		unsigned in_bits = static_cast<unsigned>(def->getIn(0)->getSize() * 8);
		if (lo >= in_bits) {
			res = ctx.bv_val(0, bits);
		} else {
			unsigned hi = lo + bits - 1;
			if (hi >= in_bits) {
				z3::expr part = a.extract(in_bits - 1, lo);
				res = z3::zext(part, hi - (in_bits - 1));
			} else {
				res = a.extract(hi, lo);
			}
		}
		break;
	}
	case CPUI_INT_NEGATE:
		res = ~get(def->getIn(0));
		break;
	case CPUI_INT_2COMP:
		res = -get(def->getIn(0));
		break;
	case CPUI_INT_ADD:
		res = get(def->getIn(0)) + get(def->getIn(1));
		break;
	case CPUI_INT_SUB:
		res = get(def->getIn(0)) - get(def->getIn(1));
		break;
	case CPUI_INT_XOR:
		res = get(def->getIn(0)) ^ get(def->getIn(1));
		break;
	case CPUI_INT_AND:
		res = get(def->getIn(0)) & get(def->getIn(1));
		break;
	case CPUI_INT_OR:
		res = get(def->getIn(0)) | get(def->getIn(1));
		break;
	case CPUI_INT_MULT:
		res = get(def->getIn(0)) * get(def->getIn(1));
		break;
	case CPUI_INT_LEFT: {
		z3::expr a = get(def->getIn(0));
		z3::expr b = get(def->getIn(1));
		unsigned b_bits = static_cast<unsigned>(def->getIn(1)->getSize() * 8);
		if (b_bits < bits) {
			res = z3::shl(a, z3::zext(b, bits - b_bits));
		} else if (b_bits > bits) {
			z3::expr oob = z3::uge(b, ctx.bv_val(static_cast<uint64_t>(bits), b_bits));
			res = z3::ite(oob, ctx.bv_val(0, bits), z3::shl(a, b.extract(bits - 1, 0)));
		} else {
			res = z3::shl(a, b);
		}
		break;
	}
	case CPUI_INT_RIGHT: {
		z3::expr a = get(def->getIn(0));
		z3::expr b = get(def->getIn(1));
		unsigned b_bits = static_cast<unsigned>(def->getIn(1)->getSize() * 8);
		if (b_bits < bits) {
			res = z3::lshr(a, z3::zext(b, bits - b_bits));
		} else if (b_bits > bits) {
			z3::expr oob = z3::uge(b, ctx.bv_val(static_cast<uint64_t>(bits), b_bits));
			res = z3::ite(oob, ctx.bv_val(0, bits), z3::lshr(a, b.extract(bits - 1, 0)));
		} else {
			res = z3::lshr(a, b);
		}
		break;
	}
	case CPUI_INT_SRIGHT: {
		z3::expr a = get(def->getIn(0));
		z3::expr b = get(def->getIn(1));
		unsigned b_bits = static_cast<unsigned>(def->getIn(1)->getSize() * 8);
		if (b_bits < bits) {
			res = z3::ashr(a, z3::zext(b, bits - b_bits));
		} else if (b_bits > bits) {
			z3::expr oob = z3::uge(b, ctx.bv_val(static_cast<uint64_t>(bits), b_bits));
			z3::expr sign_fill = z3::ashr(a, ctx.bv_val(static_cast<uint64_t>(bits - 1), bits));
			res = z3::ite(oob, sign_fill, z3::ashr(a, b.extract(bits - 1, 0)));
		} else {
			res = z3::ashr(a, b);
		}
		break;
	}
	default:
		break;
	}
	memo.emplace(vn, res);
	return res;
}

enum class CandidateKind {
	CONST,
	VAR,
	UNARY,         // ~x, -x
	VAR_CONST,     // x op c
	BIN,           // x op y
	BIN_XOR_CONST, // (x ^ y) ^ k
	NOT_BIN,       // ~(x op y)
	AND_NOT,       // x & ~y
	OR_NOT,        // x | ~y
	AFFINE,        // c0*x0 + c1*x1 + c2*x2 + k
	TERNARY_BIN    // (x0 op x1) op x2
};

struct Candidate {
	CandidateKind kind = CandidateKind::CONST;
	OpCode opc = CPUI_COPY;
	size_t a = 0;
	size_t b = 0;
	size_t c = 0;
	uint64_t k = 0;
	std::array<uint64_t, 3> coeff = { 0, 0, 0 };
	int cost = 1;
};

uint64_t evalCandidate(const Candidate &cand, const std::array<uint64_t, 3> &v, uint64_t mask)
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
		case CPUI_INT_ADD: return (x + kk) & mask;
		case CPUI_INT_XOR: return (x ^ kk) & mask;
		case CPUI_INT_AND: return (x & kk) & mask;
		case CPUI_INT_OR:  return (x | kk) & mask;
		case CPUI_INT_MULT: return (x * kk) & mask;
		default: return 0;
		}
	}
	case CandidateKind::BIN: {
		uint64_t x = v[cand.a] & mask;
		uint64_t y = v[cand.b] & mask;
		switch (cand.opc) {
		case CPUI_INT_ADD: return (x + y) & mask;
		case CPUI_INT_SUB: return (x - y) & mask;
		case CPUI_INT_XOR: return (x ^ y) & mask;
		case CPUI_INT_AND: return (x & y) & mask;
		case CPUI_INT_OR:  return (x | y) & mask;
		case CPUI_INT_MULT: return (x * y) & mask;
		default: return 0;
		}
	}
	case CandidateKind::BIN_XOR_CONST:
		return (v[cand.a] ^ v[cand.b] ^ cand.k) & mask;
	case CandidateKind::NOT_BIN: {
		uint64_t x = v[cand.a] & mask;
		uint64_t y = v[cand.b] & mask;
		switch (cand.opc) {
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
	case CandidateKind::AFFINE: {
		uint64_t acc = cand.k & mask;
		for (size_t i = 0; i < 3; ++i)
			acc = (acc + (cand.coeff[i] * (v[i] & mask))) & mask;
		return acc;
	}
	case CandidateKind::TERNARY_BIN: {
		uint64_t x = v[cand.a] & mask;
		uint64_t y = v[cand.b] & mask;
		uint64_t z = v[cand.c] & mask;
		switch (cand.opc) {
		case CPUI_INT_XOR: return (x ^ y ^ z) & mask;
		case CPUI_INT_AND: return (x & y & z) & mask;
		case CPUI_INT_OR:  return (x | y | z) & mask;
		default: return 0;
		}
	}
	}
	return 0;
}

z3::expr candidateToZ3(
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
		return (cand.opc == CPUI_INT_NEGATE) ? ~vars[cand.a] : -vars[cand.a];
	case CandidateKind::VAR_CONST:
		switch (cand.opc) {
		case CPUI_INT_ADD:  return vars[cand.a] + bv(cand.k);
		case CPUI_INT_XOR:  return vars[cand.a] ^ bv(cand.k);
		case CPUI_INT_AND:  return vars[cand.a] & bv(cand.k);
		case CPUI_INT_OR:   return vars[cand.a] | bv(cand.k);
		case CPUI_INT_MULT: return vars[cand.a] * bv(cand.k);
		default: return bv(0);
		}
	case CandidateKind::BIN:
		switch (cand.opc) {
		case CPUI_INT_ADD:  return vars[cand.a] + vars[cand.b];
		case CPUI_INT_SUB:  return vars[cand.a] - vars[cand.b];
		case CPUI_INT_XOR:  return vars[cand.a] ^ vars[cand.b];
		case CPUI_INT_AND:  return vars[cand.a] & vars[cand.b];
		case CPUI_INT_OR:   return vars[cand.a] | vars[cand.b];
		case CPUI_INT_MULT: return vars[cand.a] * vars[cand.b];
		default: return bv(0);
		}
	case CandidateKind::BIN_XOR_CONST:
		return vars[cand.a] ^ vars[cand.b] ^ bv(cand.k);
	case CandidateKind::NOT_BIN:
		switch (cand.opc) {
		case CPUI_INT_XOR: return ~(vars[cand.a] ^ vars[cand.b]);
		case CPUI_INT_AND: return ~(vars[cand.a] & vars[cand.b]);
		case CPUI_INT_OR:  return ~(vars[cand.a] | vars[cand.b]);
		default: return bv(0);
		}
	case CandidateKind::AND_NOT:
		return vars[cand.a] & (~vars[cand.b]);
	case CandidateKind::OR_NOT:
		return vars[cand.a] | (~vars[cand.b]);
	case CandidateKind::AFFINE: {
		z3::expr acc = bv(cand.k);
		for (size_t i = 0; i < vars.size(); ++i) {
			uint64_t ci = cand.coeff[i] & mask;
			if (ci == 0)
				continue;
			z3::expr term = (ci == 1) ? vars[i] : (bv(ci) * vars[i]);
			acc = acc + term;
		}
		return acc;
	}
	case CandidateKind::TERNARY_BIN:
		switch (cand.opc) {
		case CPUI_INT_XOR: return vars[cand.a] ^ vars[cand.b] ^ vars[cand.c];
		case CPUI_INT_AND: return vars[cand.a] & vars[cand.b] & vars[cand.c];
		case CPUI_INT_OR:  return vars[cand.a] | vars[cand.b] | vars[cand.c];
		default: return bv(0);
		}
	}
	return bv(0);
}

void addIfMatchesSamples(
	const Candidate &cand,
	const std::array<uint64_t, kNumSamples> &targets,
	uint64_t mask,
	int max_cost,
	std::vector<Candidate> &out)
{
	if (cand.cost >= max_cost)
		return;
	for (size_t i = 0; i < kNumSamples; ++i) {
		if (evalCandidate(cand, kSampleInputs[i], mask) != targets[i])
			return;
	}
	out.push_back(cand);
}

std::vector<Candidate> generateMatchingCandidates(
	size_t nleaves,
	const std::array<uint64_t, kNumSamples> &targets,
	uint64_t mask,
	int orig_cost)
{
	std::vector<Candidate> matches;

	// 1. Constant
	{
		Candidate c;
		c.kind = CandidateKind::CONST;
		c.k = targets[0];
		c.cost = 0;
		addIfMatchesSamples(c, targets, mask, orig_cost, matches);
	}

	// 2. Single variable / unary / variable-with-constant
	for (size_t i = 0; i < nleaves; ++i) {
		Candidate v;
		v.kind = CandidateKind::VAR;
		v.a = i;
		v.cost = 0;
		addIfMatchesSamples(v, targets, mask, orig_cost, matches);

		for (OpCode opc : { CPUI_INT_NEGATE, CPUI_INT_2COMP }) {
			Candidate u;
			u.kind = CandidateKind::UNARY;
			u.opc = opc;
			u.a = i;
			u.cost = 1;
			addIfMatchesSamples(u, targets, mask, orig_cost, matches);
		}

		// Derive constant from sample 0 (all zeros), sample (i+1) (unit e_i),
		// and sample (4+i) (all-ones on leaf i).
		uint64_t k_add = targets[0];
		uint64_t k_xor = targets[0];
		uint64_t k_or = targets[0];
		uint64_t k_and = targets[4 + i];
		uint64_t k_mul = (targets[i + 1] - targets[0]) & mask;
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
			addIfMatchesSamples(vc, targets, mask, orig_cost, matches);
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
					addIfMatchesSamples(b, targets, mask, orig_cost, matches);
				}
				if (i < j) {
					if (targets[0] != 0) {
						Candidate bxc;
						bxc.kind = CandidateKind::BIN_XOR_CONST;
						bxc.opc = CPUI_INT_XOR;
						bxc.a = i;
						bxc.b = j;
						bxc.k = targets[0] & mask;
						bxc.cost = 2;
						addIfMatchesSamples(bxc, targets, mask, orig_cost, matches);
					}
					for (OpCode opc : { CPUI_INT_XOR, CPUI_INT_AND, CPUI_INT_OR }) {
						Candidate nb;
						nb.kind = CandidateKind::NOT_BIN;
						nb.opc = opc;
						nb.a = i;
						nb.b = j;
						nb.cost = 2;
						addIfMatchesSamples(nb, targets, mask, orig_cost, matches);
					}
				}
				Candidate an;
				an.kind = CandidateKind::AND_NOT;
				an.a = i;
				an.b = j;
				an.cost = 2;
				addIfMatchesSamples(an, targets, mask, orig_cost, matches);

				Candidate on;
				on.kind = CandidateKind::OR_NOT;
				on.a = i;
				on.b = j;
				on.cost = 2;
				addIfMatchesSamples(on, targets, mask, orig_cost, matches);
			}
		}
	}

	// 4. Ternary associative ops (x ^ y ^ z, x & y & z, x | y | z)
	if (nleaves == 3) {
		for (OpCode opc : { CPUI_INT_XOR, CPUI_INT_AND, CPUI_INT_OR }) {
			Candidate t;
			t.kind = CandidateKind::TERNARY_BIN;
			t.opc = opc;
			t.a = 0;
			t.b = 1;
			t.c = 2;
			t.cost = 2;
			addIfMatchesSamples(t, targets, mask, orig_cost, matches);
		}
	}

	// 5. General affine linear combination: c0*x0 + c1*x1 + c2*x2 + k (mod 2^w)
	{
		Candidate aff;
		aff.kind = CandidateKind::AFFINE;
		aff.k = targets[0] & mask;
		int ops = 0;
		int terms = 0;
		for (size_t i = 0; i < nleaves; ++i) {
			uint64_t ci = (targets[i + 1] - aff.k) & mask;
			aff.coeff[i] = ci;
			if (ci != 0) {
				terms++;
				if (ci != 1 && ci != mask)
					ops++; // multiplication
				else if (ci == mask)
					ops++; // negation/sub
			}
		}
		if (terms > 1)
			ops += (terms - 1);
		if (aff.k != 0 && terms > 0)
			ops += 1;
		aff.cost = ops;
		if (terms > 0)
			addIfMatchesSamples(aff, targets, mask, orig_cost, matches);
	}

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
		Varnode *tmp = emitOpBefore(data, op, CPUI_INT_XOR, sz, leaves[cand.a], leaves[cand.b]);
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
	case CandidateKind::TERNARY_BIN: {
		Varnode *tmp = emitOpBefore(data, op, cand.opc, sz, leaves[cand.a], leaves[cand.b]);
		rewriteWithBinary(data, op, cand.opc, tmp, leaves[cand.c]);
		return;
	}
	case CandidateKind::AFFINE: {
		Varnode *acc = nullptr;
		for (size_t i = 0; i < leaves.size(); ++i) {
			uint64_t ci = cand.coeff[i] & mask;
			if (ci == 0)
				continue;
			if (ci == 1) {
				if (!acc)
					acc = leaves[i];
				else
					acc = emitOpBefore(data, op, CPUI_INT_ADD, sz, acc, leaves[i]);
			} else if (ci == mask) {
				// -leaves[i]
				if (!acc)
					acc = emitOpBefore(data, op, CPUI_INT_2COMP, sz, leaves[i]);
				else
					acc = emitOpBefore(data, op, CPUI_INT_SUB, sz, acc, leaves[i]);
			} else {
				Varnode *term = emitOpBefore(data, op, CPUI_INT_MULT, sz, leaves[i], data.newConstant(sz, ci));
				if (!acc)
					acc = term;
				else
					acc = emitOpBefore(data, op, CPUI_INT_ADD, sz, acc, term);
			}
		}
		if (!acc) {
			rewriteWithCopy(data, op, data.newConstant(sz, cand.k & mask));
			return;
		}
		if ((cand.k & mask) != 0) {
			rewriteWithBinary(data, op, CPUI_INT_ADD, acc, data.newConstant(sz, cand.k & mask));
		} else {
			rewriteWithCopy(data, op, acc);
		}
		return;
	}
	}
}

} // namespace

int4 ActionDeobfZ3Mba::apply(Funcdata &data)
{
	if (queries_used >= kMaxZ3QueriesPerFunc)
		return 0;

	std::vector<PcodeOp *> worklist;
	std::unordered_set<const PcodeOp *> queued;
	for (auto it = data.beginOpAlive(); it != data.endOpAlive(); ++it) {
		PcodeOp *op = *it;
		if (!op || !isMbaRootOp(op->code()))
			continue;
		Varnode *out = op->getOut();
		if (!out || !isSupportedWidth(out->getSize()))
			continue;
		// Prefer maximal roots: skip if single same-block MBA parent will encompass us.
		PcodeOp *lone = out->loneDescend();
		if (lone && lone->getParent() == op->getParent() &&
			isMbaRootOp(lone->code()) && lone->getOut() &&
			lone->getOut()->getSize() == out->getSize())
			continue;
		if (queued.insert(op).second)
			worklist.push_back(op);
	}

	if (worklist.empty())
		return 0;

	std::unique_ptr<z3::context> ctx;

	for (size_t wi = 0; wi < worklist.size(); ++wi) {
		if (queries_used >= kMaxZ3QueriesPerFunc)
			break;
		PcodeOp *op = worklist[wi];
		if (!op || op->isDead() || !op->getOut())
			continue;

		Varnode *root = op->getOut();
		const int4 sz = root->getSize();
		const unsigned bits = static_cast<unsigned>(sz * 8);
		const uint64_t mask = maskForBytes(sz);

		SubtreeInfo info;
		if (!collectSubtree(root, sz, 0, info)) {
			// Oversized maximal root: fall back top-down to same-block MBA child roots.
			for (int4 i = 0; i < op->numInput(); ++i) {
				Varnode *in = op->getIn(i);
				if (!in || !in->isWritten() || in->getSize() != sz)
					continue;
				PcodeOp *child = in->getDef();
				if (child && !child->isDead() && child->getParent() == op->getParent() &&
					isMbaRootOp(child->code()) && queued.insert(child).second) {
					worklist.push_back(child);
				}
			}
			continue;
		}
		if (info.op_count < kMinTreeOps || info.leaves.empty())
			continue;

		std::array<uint64_t, kNumSamples> targets{};
		bool eval_ok = true;
		for (size_t s = 0; s < kNumSamples; ++s) {
			std::unordered_map<const Varnode *, uint64_t> eval_memo;
			if (!evalConcrete(root, info, kSampleInputs[s], 0, eval_memo, targets[s])) {
				eval_ok = false;
				break;
			}
		}
		if (!eval_ok)
			continue;

		std::vector<Candidate> matching = generateMatchingCandidates(info.leaves.size(), targets, mask, info.op_count);
		if (matching.empty())
			continue;

		if (!ctx)
			ctx = std::make_unique<z3::context>();

		// Build Z3 AST and solver once for this root expression.
		std::vector<z3::expr> leaf_vars;
		leaf_vars.reserve(info.leaves.size());
		for (size_t i = 0; i < info.leaves.size(); ++i)
			leaf_vars.push_back(ctx->bv_const(("v" + std::to_string(i)).c_str(), bits));

		std::unordered_map<const Varnode *, z3::expr> memo;
		z3::expr orig_expr = buildZ3Expr(root, info, *ctx, leaf_vars, memo);

		z3::solver solver(*ctx);
		z3::params p(*ctx);
		p.set("timeout", kZ3TimeoutMs);
		solver.set(p);

		for (const Candidate &cand : matching) {
			if (queries_used >= kMaxZ3QueriesPerFunc)
				break;
			queries_used++;

			solver.push();
			z3::expr cand_expr = candidateToZ3(cand, *ctx, leaf_vars, bits, mask);
			solver.add(orig_expr != cand_expr);
			z3::check_result cres = solver.check();
			solver.pop();

			if (cres == z3::unsat) {
				materializeCandidate(data, op, cand, info.leaves, mask);
				count += 1;
				break;
			}
		}
	}

	return 0;
}

#endif // RZ_GHIDRA_ENABLE_Z3

} // namespace rz_ghidra_deobf
