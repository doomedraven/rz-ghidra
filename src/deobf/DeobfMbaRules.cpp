// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

/**
 * \file
 * \brief Clean-room algebraic MBA simplification rules on Ghidra SSA P-code
 */

#include "DeobfMbaRules.h"

#include <op.hh>
#include <varnode.hh>

#include <vector>

using namespace ghidra;

namespace rz_ghidra_deobf {

namespace {

constexpr int kMaxFlatDepth = 4;
constexpr size_t kMaxFlatTerms = 8;

static bool vnPtrOrConstSame(const Varnode *a, const Varnode *b) {
	if (a == b) {
		return true;
	}
	if (!a || !b || a->getSize() != b->getSize()) {
		return false;
	}
	return a->isConstant() && b->isConstant() && a->getOffset() == b->getOffset();
}

static bool vnSame(const Varnode *a, const Varnode *b) {
	if (vnPtrOrConstSame(a, b)) {
		return true;
	}
	if (!a || !b || a->getSize() != b->getSize()) {
		return false;
	}
	if (a->isWritten() && b->isWritten()) {
		const PcodeOp *da = a->getDef();
		const PcodeOp *db = b->getDef();
		if (!da || !db) {
			return false;
		}
		if (da->isCseMatch(db)) {
			return true;
		}
		if (da->code() == db->code() && da->isCommutative() &&
			(da->getEvalType() & (PcodeOp::unary | PcodeOp::binary)) != 0 &&
			da->numInput() == 2 && db->numInput() == 2) {
			if (vnPtrOrConstSame(da->getIn(0), db->getIn(1)) &&
				vnPtrOrConstSame(da->getIn(1), db->getIn(0))) {
				return true;
			}
		}
	}
	return false;
}

static bool canReuseInput(const Varnode *vn) {
	return vn != nullptr && (vn->isConstant() || !vn->isFree());
}

static bool matchNot(Varnode *vn, Varnode *&inner) {
	if (!vn || !vn->isWritten() || vn->getSize() <= 0 || vn->getSize() > 8) {
		return false;
	}
	PcodeOp *def = vn->getDef();
	if (def->code() == CPUI_INT_NEGATE) {
		inner = def->getIn(0);
		return inner->getSize() == vn->getSize();
	}
	if (def->code() == CPUI_INT_XOR) {
		uintb all_ones = calc_mask(vn->getSize());
		if (def->getIn(1)->isConstant() && (def->getIn(1)->getOffset() & all_ones) == all_ones) {
			inner = def->getIn(0);
			return inner->getSize() == vn->getSize();
		}
		if (def->getIn(0)->isConstant() && (def->getIn(0)->getOffset() & all_ones) == all_ones) {
			inner = def->getIn(1);
			return inner->getSize() == vn->getSize();
		}
	}
	return false;
}

static bool matchBinOp(Varnode *vn, OpCode opc, Varnode *&a, Varnode *&b) {
	if (!vn || !vn->isWritten()) {
		return false;
	}
	PcodeOp *def = vn->getDef();
	if (def->code() != opc) {
		return false;
	}
	a = def->getIn(0);
	b = def->getIn(1);
	return a->getSize() == vn->getSize() && b->getSize() == vn->getSize();
}

static bool matchSamePair(const Varnode *a1, const Varnode *b1, const Varnode *a2, const Varnode *b2) {
	return (vnSame(a1, a2) && vnSame(b1, b2)) || (vnSame(a1, b2) && vnSame(b1, a2));
}

/**
 * \brief Match 2 * z expressed as MULT(z, 2), LEFT(z, 1), or ADD(z, z).
 */
static bool matchMul2(Varnode *vn, Varnode *&inner) {
	if (!vn || !vn->isWritten()) {
		return false;
	}
	PcodeOp *def = vn->getDef();
	uintb mask = calc_mask(vn->getSize());
	if (def->code() == CPUI_INT_MULT) {
		if (def->getIn(1)->isConstant() && (def->getIn(1)->getOffset() & mask) == 2) {
			inner = def->getIn(0);
			return inner->getSize() == vn->getSize();
		}
		if (def->getIn(0)->isConstant() && (def->getIn(0)->getOffset() & mask) == 2) {
			inner = def->getIn(1);
			return inner->getSize() == vn->getSize();
		}
	} else if (def->code() == CPUI_INT_LEFT) {
		if (def->getIn(1)->isConstant() && def->getIn(1)->getOffset() == 1) {
			inner = def->getIn(0);
			return inner->getSize() == vn->getSize();
		}
	} else if (def->code() == CPUI_INT_ADD) {
		if (vnSame(def->getIn(0), def->getIn(1))) {
			inner = def->getIn(0);
			return inner->getSize() == vn->getSize();
		}
	}
	return false;
}

/**
 * \brief Match -2 * z expressed as MULT(z, -2).
 */
static bool matchNegMul2(Varnode *vn, Varnode *&inner) {
	if (!vn || !vn->isWritten() || vn->getSize() <= 0 || vn->getSize() > 8) {
		return false;
	}
	PcodeOp *def = vn->getDef();
	if (def->code() != CPUI_INT_MULT) {
		return false;
	}
	uintb mask = calc_mask(vn->getSize());
	uintb neg2 = (static_cast<uintb>(-2LL)) & mask;
	Varnode *m0 = def->getIn(0);
	Varnode *m1 = def->getIn(1);
	if (m1->isConstant() && (m1->getOffset() & mask) == neg2) {
		inner = m0;
		return inner->getSize() == vn->getSize();
	}
	if (m0->isConstant() && (m0->getOffset() & mask) == neg2) {
		inner = m1;
		return inner->getSize() == vn->getSize();
	}
	return false;
}

struct AndNotMatch {
	Varnode *pos;
	Varnode *neg;
};

/**
 * \brief Collect all (pos & ~neg) interpretations of \p vn (up to 2 when matching ~a & ~b).
 */
static int matchAndNotAll(Varnode *vn, AndNotMatch out[2]) {
	Varnode *a = nullptr;
	Varnode *b = nullptr;
	if (!matchBinOp(vn, CPUI_INT_AND, a, b)) {
		return 0;
	}
	int n = 0;
	Varnode *inner = nullptr;
	if (matchNot(b, inner)) {
		out[n++] = { a, inner };
	}
	if (matchNot(a, inner)) {
		out[n++] = { b, inner };
	}
	return n;
}

static bool matchNotOfBinOp(Varnode *vn, OpCode opc, Varnode *&a, Varnode *&b) {
	Varnode *inner = nullptr;
	return matchNot(vn, inner) && matchBinOp(inner, opc, a, b);
}

/**
 * \brief Match -z expressed as CPUI_INT_2COMP(z) or CPUI_INT_MULT(z, -1)
 *        (Ghidra's RuleSub2Add canonicalizes a - b into a + b * -1 during mainloop).
 */
static bool matchNegated(Varnode *vn, Varnode *&inner) {
	if (!vn || !vn->isWritten() || vn->getSize() <= 0 || vn->getSize() > 8) {
		return false;
	}
	PcodeOp *def = vn->getDef();
	if (def->code() == CPUI_INT_2COMP) {
		inner = def->getIn(0);
		return inner->getSize() == vn->getSize();
	}
	if (def->code() == CPUI_INT_MULT) {
		uintb neg1 = calc_mask(vn->getSize());
		Varnode *m0 = def->getIn(0);
		Varnode *m1 = def->getIn(1);
		if (m1->isConstant() && (m1->getOffset() & neg1) == neg1) {
			inner = m0;
			return inner->getSize() == vn->getSize();
		}
		if (m0->isConstant() && (m0->getOffset() & neg1) == neg1) {
			inner = m1;
			return inner->getSize() == vn->getSize();
		}
	}
	return false;
}

static int4 rewriteBinOp(Funcdata &data, PcodeOp *op, OpCode new_opc, Varnode *a, Varnode *b) {
	if (!canReuseInput(a) || !canReuseInput(b)) {
		return 0;
	}
	data.opSetOpcode(op, new_opc);
	data.opSetInput(op, a, 0);
	data.opSetInput(op, b, 1);
	return 1;
}

static int4 rewriteUnaryToBinOp(Funcdata &data, PcodeOp *op, OpCode new_opc, Varnode *a, Varnode *b) {
	if (!canReuseInput(a) || !canReuseInput(b)) {
		return 0;
	}
	data.opSetOpcode(op, new_opc);
	data.opSetInput(op, a, 0);
	data.opInsertInput(op, b, 1);
	return 1;
}

static int4 rewriteCopy(Funcdata &data, PcodeOp *op, Varnode *src) {
	if (!canReuseInput(src)) {
		return 0;
	}
	data.opSetOpcode(op, CPUI_COPY);
	while (op->numInput() > 1) {
		data.opRemoveInput(op, op->numInput() - 1);
	}
	data.opSetInput(op, src, 0);
	return 1;
}

static int4 rewriteUnary(Funcdata &data, PcodeOp *op, OpCode new_opc, Varnode *src) {
	if (!canReuseInput(src)) {
		return 0;
	}
	data.opSetOpcode(op, new_opc);
	while (op->numInput() > 1) {
		data.opRemoveInput(op, op->numInput() - 1);
	}
	data.opSetInput(op, src, 0);
	return 1;
}

struct AddTerm {
	Varnode *vn;
	bool neg; ///< false for +vn, true for -vn
};

/**
 * \brief Flatten an additive tree of CPUI_INT_ADD / CPUI_INT_SUB / unary negation
 *        while keeping ADD(a, a) intact so matchMul2 recognizes 2*a.
 */
static void collectAddTerms(Varnode *vn, bool neg, int depth, int4 sz, std::vector<AddTerm> &terms) {
	if (!vn || vn->getSize() != sz) {
		terms.push_back({ vn, neg });
		return;
	}
	if (depth < kMaxFlatDepth && terms.size() < kMaxFlatTerms && vn->isWritten()) {
		PcodeOp *def = vn->getDef();
		OpCode opc = def->code();
		if (opc == CPUI_INT_ADD) {
			Varnode *a = def->getIn(0);
			Varnode *b = def->getIn(1);
			if (a->getSize() == sz && b->getSize() == sz && !vnSame(a, b) &&
				terms.size() + 1 < kMaxFlatTerms) {
				collectAddTerms(a, neg, depth + 1, sz, terms);
				collectAddTerms(b, neg, depth + 1, sz, terms);
				return;
			}
		} else if (opc == CPUI_INT_SUB) {
			Varnode *a = def->getIn(0);
			Varnode *b = def->getIn(1);
			if (a->getSize() == sz && b->getSize() == sz &&
				terms.size() + 1 < kMaxFlatTerms) {
				collectAddTerms(a, neg, depth + 1, sz, terms);
				collectAddTerms(b, !neg, depth + 1, sz, terms);
				return;
			}
		} else {
			Varnode *inner = nullptr;
			if (matchNegated(vn, inner)) {
				collectAddTerms(inner, !neg, depth + 1, sz, terms);
				return;
			}
		}
	}
	terms.push_back({ vn, neg });
}

struct SumReplacement {
	enum Kind {
		NONE,
		SINGLE_VN, ///< Replace matched terms with (+/- a)
		TWO_VNS,   ///< Replace matched terms with (+/- a) + (+/- b)
		NEW_BINOP  ///< Replace matched terms with +/- opc(a, b)
	};
	Kind kind = NONE;
	OpCode opc = CPUI_COPY;
	Varnode *a = nullptr;
	Varnode *b = nullptr;
	bool neg_a = false;
	bool neg_b = false;
};

static bool isConstPlusOne(const AddTerm &t, uintb all_ones) {
	if (!t.vn || !t.vn->isConstant()) {
		return false;
	}
	uintb v = t.vn->getOffset() & all_ones;
	return (!t.neg && v == 1) || (t.neg && v == all_ones);
}

static bool isConstMinusOne(const AddTerm &t, uintb all_ones) {
	if (!t.vn || !t.vn->isConstant()) {
		return false;
	}
	uintb v = t.vn->getOffset() & all_ones;
	return (t.neg && v == 1) || (!t.neg && v == all_ones);
}

/**
 * \brief Try to simplify a pair of flat additive terms (t1, t2) into a strictly simpler form.
 */
static SumReplacement matchAdditivePair(const AddTerm &t1, const AddTerm &t2, uintb all_ones) {
	SumReplacement rep;
	Varnode *xa = nullptr, *xb = nullptr;
	Varnode *oa = nullptr, *ob = nullptr;
	Varnode *aa = nullptr, *ab = nullptr;
	Varnode *mul_in = nullptr;
	AndNotMatch anm[2];

	/* Same-sign pairs: (+p + q) or (-p - q) = -(p + q) */
	if (t1.neg == t2.neg) {
		bool sign = t1.neg;
		const AddTerm pair[2][2] = { { t1, t2 }, { t2, t1 } };
		for (int s = 0; s < 2; s++) {
			Varnode *p = pair[s][0].vn;
			Varnode *q = pair[s][1].vn;

			/* ~(-x) + 1 -> x ; ~x + 1 -> -x (and negated: -(~x) - 1 -> x) */
			Varnode *nx = nullptr;
			if (!sign && isConstPlusOne(pair[s][1], all_ones) && matchNot(p, nx)) {
				Varnode *neg_x = nullptr;
				if (matchNegated(nx, neg_x) && canReuseInput(neg_x)) {
					rep.kind = SumReplacement::SINGLE_VN;
					rep.a = neg_x;
					rep.neg_a = false;
					return rep;
				}
				if (canReuseInput(nx)) {
					rep.kind = SumReplacement::SINGLE_VN;
					rep.a = nx;
					rep.neg_a = true;
					return rep;
				}
			}
			if (sign && isConstMinusOne(pair[s][1], all_ones) && matchNot(p, nx) && canReuseInput(nx)) {
				rep.kind = SumReplacement::SINGLE_VN;
				rep.a = nx;
				rep.neg_a = false;
				return rep;
			}

			/* (x ^ y) + 2*(x & y) -> x + y */
			if (matchBinOp(p, CPUI_INT_XOR, xa, xb) && matchMul2(q, mul_in) &&
				matchBinOp(mul_in, CPUI_INT_AND, aa, ab) && matchSamePair(xa, xb, aa, ab) &&
				canReuseInput(xa) && canReuseInput(xb)) {
				rep.kind = SumReplacement::TWO_VNS;
				rep.a = xa;
				rep.b = xb;
				rep.neg_a = sign;
				rep.neg_b = sign;
				return rep;
			}

			/* (x | y) + (x & y) -> x + y */
			if (matchBinOp(p, CPUI_INT_OR, oa, ob) && matchBinOp(q, CPUI_INT_AND, aa, ab) &&
				matchSamePair(oa, ob, aa, ab) && canReuseInput(oa) && canReuseInput(ob)) {
				rep.kind = SumReplacement::TWO_VNS;
				rep.a = oa;
				rep.b = ob;
				rep.neg_a = sign;
				rep.neg_b = sign;
				return rep;
			}

			/* (x ^ y) + (x & y) -> x | y */
			if (matchBinOp(p, CPUI_INT_XOR, xa, xb) && matchBinOp(q, CPUI_INT_AND, aa, ab) &&
				matchSamePair(xa, xb, aa, ab) && canReuseInput(xa) && canReuseInput(xb)) {
				rep.kind = SumReplacement::NEW_BINOP;
				rep.opc = CPUI_INT_OR;
				rep.a = xa;
				rep.b = xb;
				rep.neg_a = sign;
				return rep;
			}

			/* (x & ~y) + y -> x | y */
			int n_an = matchAndNotAll(p, anm);
			for (int k = 0; k < n_an; k++) {
				if (vnSame(anm[k].neg, q) && canReuseInput(anm[k].pos) && canReuseInput(anm[k].neg)) {
					rep.kind = SumReplacement::NEW_BINOP;
					rep.opc = CPUI_INT_OR;
					rep.a = anm[k].pos;
					rep.b = anm[k].neg;
					rep.neg_a = sign;
					return rep;
				}
			}

			/* (x ^ y) + MULT(y & ~x, -2) -> x - y */
			Varnode *z = nullptr;
			if (matchBinOp(p, CPUI_INT_XOR, xa, xb) && matchNegMul2(q, z)) {
				int nz = matchAndNotAll(z, anm);
				for (int k = 0; k < nz; k++) {
					if (matchSamePair(xa, xb, anm[k].pos, anm[k].neg) &&
						canReuseInput(anm[k].neg) && canReuseInput(anm[k].pos)) {
						rep.kind = SumReplacement::TWO_VNS;
						rep.a = anm[k].neg;
						rep.b = anm[k].pos;
						rep.neg_a = sign;
						rep.neg_b = !sign;
						return rep;
					}
				}
			}
		}
		return rep;
	}

	/* Opposite-sign pairs: (+p - q) */
	const AddTerm &pos_t = t1.neg ? t2 : t1;
	const AddTerm &neg_t = t1.neg ? t1 : t2;
	Varnode *p = pos_t.vn;
	Varnode *q = neg_t.vn;

	/* (~x) - (-1) == (~x) + 1 */
	Varnode *nx = nullptr;
	if (isConstPlusOne(neg_t, all_ones) && matchNot(p, nx)) {
		Varnode *neg_x = nullptr;
		if (matchNegated(nx, neg_x) && canReuseInput(neg_x)) {
			rep.kind = SumReplacement::SINGLE_VN;
			rep.a = neg_x;
			rep.neg_a = false;
			return rep;
		}
		if (canReuseInput(nx)) {
			rep.kind = SumReplacement::SINGLE_VN;
			rep.a = nx;
			rep.neg_a = true;
			return rep;
		}
	}

	/* (-1) + (-(~x)) -> x */
	if (isConstMinusOne(pos_t, all_ones) && matchNot(q, nx) && canReuseInput(nx)) {
		rep.kind = SumReplacement::SINGLE_VN;
		rep.a = nx;
		rep.neg_a = false;
		return rep;
	}

	/* (x | y) - (x & y) -> x ^ y ; (x | y) - (x ^ y) -> x & y ; (~x | y) - (~x) -> x & y */
	if (matchBinOp(p, CPUI_INT_OR, oa, ob)) {
		if (matchBinOp(q, CPUI_INT_AND, aa, ab) && matchSamePair(oa, ob, aa, ab) &&
			canReuseInput(oa) && canReuseInput(ob)) {
			rep.kind = SumReplacement::NEW_BINOP;
			rep.opc = CPUI_INT_XOR;
			rep.a = oa;
			rep.b = ob;
			rep.neg_a = false;
			return rep;
		}
		if (matchBinOp(q, CPUI_INT_XOR, xa, xb) && matchSamePair(oa, ob, xa, xb) &&
			canReuseInput(oa) && canReuseInput(ob)) {
			rep.kind = SumReplacement::NEW_BINOP;
			rep.opc = CPUI_INT_AND;
			rep.a = oa;
			rep.b = ob;
			rep.neg_a = false;
			return rep;
		}
		Varnode *nx_q = nullptr;
		if (matchNot(q, nx_q) && canReuseInput(nx_q)) {
			if (vnSame(oa, q) && canReuseInput(ob)) {
				rep.kind = SumReplacement::NEW_BINOP;
				rep.opc = CPUI_INT_AND;
				rep.a = nx_q;
				rep.b = ob;
				rep.neg_a = false;
				return rep;
			}
			if (vnSame(ob, q) && canReuseInput(oa)) {
				rep.kind = SumReplacement::NEW_BINOP;
				rep.opc = CPUI_INT_AND;
				rep.a = nx_q;
				rep.b = oa;
				rep.neg_a = false;
				return rep;
			}
		}
	}

	/* 2*(x | y) - (x ^ y) -> x + y */
	if (matchMul2(p, mul_in) && matchBinOp(mul_in, CPUI_INT_OR, oa, ob) &&
		matchBinOp(q, CPUI_INT_XOR, xa, xb) && matchSamePair(oa, ob, xa, xb) &&
		canReuseInput(oa) && canReuseInput(ob)) {
		rep.kind = SumReplacement::TWO_VNS;
		rep.a = oa;
		rep.b = ob;
		rep.neg_a = false;
		rep.neg_b = false;
		return rep;
	}

	/* (x ^ y) - 2*(y & ~x) -> x - y */
	if (matchBinOp(p, CPUI_INT_XOR, xa, xb) && matchMul2(q, mul_in)) {
		int nz = matchAndNotAll(mul_in, anm);
		for (int k = 0; k < nz; k++) {
			if (matchSamePair(xa, xb, anm[k].pos, anm[k].neg) &&
				canReuseInput(anm[k].neg) && canReuseInput(anm[k].pos)) {
				rep.kind = SumReplacement::TWO_VNS;
				rep.a = anm[k].neg;
				rep.b = anm[k].pos;
				rep.neg_a = false;
				rep.neg_b = true;
				return rep;
			}
		}
	}

	/* (~(x & y)) - (~(x | y)) -> x ^ y */
	if (matchNotOfBinOp(p, CPUI_INT_AND, aa, ab) &&
		matchNotOfBinOp(q, CPUI_INT_OR, oa, ob) && matchSamePair(aa, ab, oa, ob) &&
		canReuseInput(aa) && canReuseInput(ab)) {
		rep.kind = SumReplacement::NEW_BINOP;
		rep.opc = CPUI_INT_XOR;
		rep.a = aa;
		rep.b = ab;
		rep.neg_a = false;
		return rep;
	}

	return rep;
}

static int4 emitReducedSum(Funcdata &data, PcodeOp *op, int4 sz,
	const std::vector<AddTerm> &kept, const SumReplacement &rep) {
	for (const AddTerm &t : kept) {
		if (!canReuseInput(t.vn)) {
			return 0;
		}
	}
	if (rep.kind == SumReplacement::SINGLE_VN) {
		if (!canReuseInput(rep.a)) {
			return 0;
		}
	} else if (rep.kind == SumReplacement::TWO_VNS || rep.kind == SumReplacement::NEW_BINOP) {
		if (!canReuseInput(rep.a) || !canReuseInput(rep.b)) {
			return 0;
		}
	} else {
		return 0;
	}

	std::vector<AddTerm> reduced = kept;
	if (rep.kind == SumReplacement::SINGLE_VN) {
		reduced.push_back({ rep.a, rep.neg_a });
	} else if (rep.kind == SumReplacement::TWO_VNS) {
		reduced.push_back({ rep.a, rep.neg_a });
		reduced.push_back({ rep.b, rep.neg_b });
	} else {
		PcodeOp *newop = data.newOp(2, op->getAddr());
		Varnode *outvn = data.newUniqueOut(sz, newop);
		data.opSetOpcode(newop, rep.opc);
		data.opSetInput(newop, rep.a, 0);
		data.opSetInput(newop, rep.b, 1);
		data.opInsertBefore(newop, op);
		reduced.push_back({ outvn, rep.neg_a });
	}

	if (reduced.empty()) {
		return 0;
	}
	/* Place a positive term first when available to avoid an extra leading 2COMP. */
	if (reduced[0].neg) {
		for (size_t i = 1; i < reduced.size(); ++i) {
			if (!reduced[i].neg) {
				std::swap(reduced[0], reduced[i]);
				break;
			}
		}
	}

	if (reduced.size() == 1) {
		if (!reduced[0].neg) {
			return rewriteCopy(data, op, reduced[0].vn);
		}
		return rewriteUnary(data, op, CPUI_INT_2COMP, reduced[0].vn);
	}

	Varnode *acc = reduced[0].vn;
	if (reduced[0].neg) {
		PcodeOp *negop = data.newOp(1, op->getAddr());
		Varnode *negout = data.newUniqueOut(sz, negop);
		data.opSetOpcode(negop, CPUI_INT_2COMP);
		data.opSetInput(negop, reduced[0].vn, 0);
		data.opInsertBefore(negop, op);
		acc = negout;
	}

	for (size_t m = 1; m + 1 < reduced.size(); ++m) {
		PcodeOp *step = data.newOp(2, op->getAddr());
		Varnode *stepout = data.newUniqueOut(sz, step);
		data.opSetOpcode(step, reduced[m].neg ? CPUI_INT_SUB : CPUI_INT_ADD);
		data.opSetInput(step, acc, 0);
		data.opSetInput(step, reduced[m].vn, 1);
		data.opInsertBefore(step, op);
		acc = stepout;
	}

	const AddTerm &last = reduced.back();
	return rewriteBinOp(data, op, last.neg ? CPUI_INT_SUB : CPUI_INT_ADD, acc, last.vn);
}

/**
 * \brief N-ary additive MBA matcher over flattened ADD/SUB trees (handles 3+ term reassociations
 *        such as z + (x ^ y) + 2*(x & y) -> z + x + y).
 */
static int4 trySimplifyNarySum(PcodeOp *op, Funcdata &data) {
	Varnode *lhs = op->getIn(0);
	Varnode *rhs = op->getIn(1);
	int4 sz = lhs->getSize();
	if (sz != rhs->getSize() || sz <= 0 || sz > 8) {
		return 0;
	}
	std::vector<AddTerm> terms;
	terms.reserve(kMaxFlatTerms);
	bool rhs_neg = (op->code() == CPUI_INT_SUB);
	collectAddTerms(lhs, false, 0, sz, terms);
	collectAddTerms(rhs, rhs_neg, 0, sz, terms);
	if (terms.size() < 3) {
		return 0;
	}
	uintb all_ones = calc_mask(sz);

	/* 1. Pairwise simplifications across any two terms in the flat sum */
	for (size_t i = 0; i < terms.size(); ++i) {
		for (size_t j = i + 1; j < terms.size(); ++j) {
			SumReplacement rep = matchAdditivePair(terms[i], terms[j], all_ones);
			if (rep.kind == SumReplacement::NONE) {
				continue;
			}
			std::vector<AddTerm> kept;
			kept.reserve(terms.size() - 2);
			for (size_t k = 0; k < terms.size(); ++k) {
				if (k != i && k != j) {
					kept.push_back(terms[k]);
				}
			}
			if (int4 res = emitReducedSum(data, op, sz, kept, rep)) {
				return res;
			}
		}
	}

	/* 2. 3-term simplifications:
	 *    x + y - 2*(x & y) -> x ^ y
	 *    x + y - (x | y)   -> x & y
	 *    x + y - (x & y)   -> x | y
	 *    (and negated counterparts) */
	for (size_t k = 0; k < terms.size(); ++k) {
		Varnode *a = nullptr;
		Varnode *b = nullptr;
		OpCode repl_opc = CPUI_COPY;
		bool want_xy_neg = false;

		Varnode *mul_in = nullptr;
		if (terms[k].neg && matchMul2(terms[k].vn, mul_in) &&
			matchBinOp(mul_in, CPUI_INT_AND, a, b)) {
			repl_opc = CPUI_INT_XOR;
			want_xy_neg = false;
		} else if (!terms[k].neg && matchNegMul2(terms[k].vn, mul_in) &&
			matchBinOp(mul_in, CPUI_INT_AND, a, b)) {
			repl_opc = CPUI_INT_XOR;
			want_xy_neg = false;
		} else if (!terms[k].neg && matchMul2(terms[k].vn, mul_in) &&
			matchBinOp(mul_in, CPUI_INT_AND, a, b)) {
			repl_opc = CPUI_INT_XOR;
			want_xy_neg = true;
		} else if (matchBinOp(terms[k].vn, CPUI_INT_OR, a, b)) {
			repl_opc = CPUI_INT_AND;
			want_xy_neg = !terms[k].neg;
		} else if (matchBinOp(terms[k].vn, CPUI_INT_AND, a, b)) {
			repl_opc = CPUI_INT_OR;
			want_xy_neg = !terms[k].neg;
		} else {
			continue;
		}

		if (!canReuseInput(a) || !canReuseInput(b)) {
			continue;
		}
		size_t idx_a = terms.size();
		size_t idx_b = terms.size();
		for (size_t m = 0; m < terms.size(); ++m) {
			if (m == k || terms[m].neg != want_xy_neg) {
				continue;
			}
			if (idx_a == terms.size() && vnSame(terms[m].vn, a)) {
				idx_a = m;
			} else if (idx_b == terms.size() && vnSame(terms[m].vn, b)) {
				idx_b = m;
			}
		}
		if (idx_a == terms.size() || idx_b == terms.size()) {
			continue;
		}
		SumReplacement rep;
		rep.kind = SumReplacement::NEW_BINOP;
		rep.opc = repl_opc;
		rep.a = a;
		rep.b = b;
		rep.neg_a = want_xy_neg;

		std::vector<AddTerm> kept;
		kept.reserve(terms.size() - 3);
		for (size_t m = 0; m < terms.size(); ++m) {
			if (m != k && m != idx_a && m != idx_b) {
				kept.push_back(terms[m]);
			}
		}
		if (int4 res = emitReducedSum(data, op, sz, kept, rep)) {
			return res;
		}
	}

	return 0;
}

/**
 * \brief Linear MBA simplifications rooted at CPUI_INT_ADD.
 *
 * Covers:
 * - (x ^ y) + 2*(x & y)   -> x + y
 * - (x | y) + (x & y)     -> x + y
 * - (x ^ y) + (x & y)     -> x | y
 * - (x & ~y) + y          -> x | y
 * - ~x + 1                -> -x
 * - (x + ~y) + 1          -> x - y
 * - x + (~y + 1)          -> x - y
 * - (x ^ y) + (-2*(~x & y)) -> x - y
 * - Reassociated 3+ term sums via trySimplifyNarySum()
 */
class RuleMbaAdd : public Rule {
public:
	explicit RuleMbaAdd(const string &g) : Rule(g, 0, "deobf_mba_add") {}
	Rule *clone(const ActionGroupList &grouplist) const override {
		if (!grouplist.contains(getGroup())) {
			return nullptr;
		}
		return new RuleMbaAdd(getGroup());
	}
	void getOpList(vector<uint4> &oplist) const override {
		oplist.push_back(CPUI_INT_ADD);
	}
	int4 applyOp(PcodeOp *op, Funcdata &data) override {
		Varnode *lhs = op->getIn(0);
		Varnode *rhs = op->getIn(1);
		if (lhs->getSize() != rhs->getSize() || lhs->getSize() <= 0 || lhs->getSize() > 8) {
			return 0;
		}
		const Varnode *sides[2][2] = { { lhs, rhs }, { rhs, lhs } };
		uintb all_ones = calc_mask(lhs->getSize());

		for (int s = 0; s < 2; s++) {
			Varnode *p = const_cast<Varnode *>(sides[s][0]);
			Varnode *q = const_cast<Varnode *>(sides[s][1]);

			/* ~(-x) + 1 -> x ; ~x + 1 -> -x */
			Varnode *nx = nullptr;
			if (q->isConstant() && (q->getOffset() & all_ones) == 1 && matchNot(p, nx)) {
				Varnode *neg_x = nullptr;
				if (matchNegated(nx, neg_x)) {
					if (int4 res = rewriteCopy(data, op, neg_x)) {
						return res;
					}
				}
				if (int4 res = rewriteUnary(data, op, CPUI_INT_2COMP, nx)) {
					return res;
				}
			}

			/* -(~x) + (-1) -> x */
			Varnode *p_neg = nullptr;
			if (q->isConstant() && (q->getOffset() & all_ones) == all_ones &&
				matchNegated(p, p_neg) && matchNot(p_neg, nx)) {
				if (int4 res = rewriteCopy(data, op, nx)) {
					return res;
				}
			}

			/* (x + ~y) + 1 -> x - y */
			if (q->isConstant() && (q->getOffset() & all_ones) == 1) {
				Varnode *a = nullptr;
				Varnode *b = nullptr;
				if (matchBinOp(p, CPUI_INT_ADD, a, b)) {
					Varnode *ny = nullptr;
					if (matchNot(b, ny)) {
						if (int4 res = rewriteBinOp(data, op, CPUI_INT_SUB, a, ny)) {
							return res;
						}
					}
					if (matchNot(a, ny)) {
						if (int4 res = rewriteBinOp(data, op, CPUI_INT_SUB, b, ny)) {
							return res;
						}
					}
				}
			}

			/* (x ^ y) + 2*(x & y) -> x + y */
			Varnode *xa = nullptr, *xb = nullptr;
			Varnode *mul_in = nullptr;
			if (matchBinOp(p, CPUI_INT_XOR, xa, xb) && matchMul2(q, mul_in)) {
				Varnode *aa = nullptr, *ab = nullptr;
				if (matchBinOp(mul_in, CPUI_INT_AND, aa, ab) && matchSamePair(xa, xb, aa, ab)) {
					if (int4 res = rewriteBinOp(data, op, CPUI_INT_ADD, xa, xb)) {
						return res;
					}
				}
			}

			/* (x | y) + (x & y) -> x + y */
			Varnode *oa = nullptr, *ob = nullptr;
			Varnode *aa = nullptr, *ab = nullptr;
			if (matchBinOp(p, CPUI_INT_OR, oa, ob) && matchBinOp(q, CPUI_INT_AND, aa, ab) &&
				matchSamePair(oa, ob, aa, ab)) {
				if (int4 res = rewriteBinOp(data, op, CPUI_INT_ADD, oa, ob)) {
					return res;
				}
			}

			/* (x ^ y) + (x & y) -> x | y */
			if (matchBinOp(p, CPUI_INT_XOR, xa, xb) && matchBinOp(q, CPUI_INT_AND, aa, ab) &&
				matchSamePair(xa, xb, aa, ab)) {
				if (int4 res = rewriteBinOp(data, op, CPUI_INT_OR, xa, xb)) {
					return res;
				}
			}

			/* (x & ~y) + y -> x | y */
			AndNotMatch anm[2];
			int n_an = matchAndNotAll(p, anm);
			for (int k = 0; k < n_an; k++) {
				if (vnSame(anm[k].neg, q)) {
					if (int4 res = rewriteBinOp(data, op, CPUI_INT_OR, anm[k].pos, anm[k].neg)) {
						return res;
					}
				}
			}

			/* Ghidra canonicalizes a - b as a + (-b) or a + b * -1, so match:
			 * (x | y) + (-(x & y)) -> x ^ y
			 * (x | y) + (-(x ^ y)) -> x & y
			 * (~x | y) + (-(~x))   -> x & y
			 * (x + y) + (-2*(x & y)) -> x ^ y
			 * (x ^ y) + (-2*(~x & y)) -> x - y
			 */
			Varnode *neg_in = nullptr;
			if (matchNegated(q, neg_in)) {
				if (matchBinOp(p, CPUI_INT_OR, oa, ob)) {
					if (matchBinOp(neg_in, CPUI_INT_AND, aa, ab) && matchSamePair(oa, ob, aa, ab)) {
						if (int4 res = rewriteBinOp(data, op, CPUI_INT_XOR, oa, ob)) {
							return res;
						}
					}
					if (matchBinOp(neg_in, CPUI_INT_XOR, xa, xb) && matchSamePair(oa, ob, xa, xb)) {
						if (int4 res = rewriteBinOp(data, op, CPUI_INT_AND, oa, ob)) {
							return res;
						}
					}
					/* (~x | y) + (-(~x)) -> x & y */
					Varnode *nx_neg = nullptr;
					if (matchNot(neg_in, nx_neg)) {
						if (vnSame(oa, neg_in)) {
							if (int4 res = rewriteBinOp(data, op, CPUI_INT_AND, nx_neg, ob)) {
								return res;
							}
						}
						if (vnSame(ob, neg_in)) {
							if (int4 res = rewriteBinOp(data, op, CPUI_INT_AND, nx_neg, oa)) {
								return res;
							}
						}
					}
				}
				if (matchBinOp(p, CPUI_INT_ADD, oa, ob)) {
					if (matchMul2(neg_in, mul_in) && matchBinOp(mul_in, CPUI_INT_AND, aa, ab) &&
						matchSamePair(oa, ob, aa, ab)) {
						if (int4 res = rewriteBinOp(data, op, CPUI_INT_XOR, oa, ob)) {
							return res;
						}
					}
					if (matchBinOp(neg_in, CPUI_INT_OR, aa, ab) && matchSamePair(oa, ob, aa, ab)) {
						if (int4 res = rewriteBinOp(data, op, CPUI_INT_AND, oa, ob)) {
							return res;
						}
					}
					if (matchBinOp(neg_in, CPUI_INT_AND, aa, ab) && matchSamePair(oa, ob, aa, ab)) {
						if (int4 res = rewriteBinOp(data, op, CPUI_INT_OR, oa, ob)) {
							return res;
						}
					}
				}
				if (matchBinOp(p, CPUI_INT_XOR, xa, xb) && matchMul2(neg_in, mul_in)) {
					int nz = matchAndNotAll(mul_in, anm);
					for (int k = 0; k < nz; k++) {
						if (matchSamePair(xa, xb, anm[k].pos, anm[k].neg)) {
							/* (x ^ y) - 2*(y & ~x) -> x - y */
							if (int4 res = rewriteBinOp(data, op, CPUI_INT_SUB, anm[k].neg, anm[k].pos)) {
								return res;
							}
						}
					}
				}
				/* 2*(x | y) + (-(x ^ y)) -> x + y */
				if (matchMul2(p, mul_in) && matchBinOp(mul_in, CPUI_INT_OR, oa, ob) &&
					matchBinOp(neg_in, CPUI_INT_XOR, xa, xb) && matchSamePair(oa, ob, xa, xb)) {
					if (int4 res = rewriteBinOp(data, op, CPUI_INT_ADD, oa, ob)) {
						return res;
					}
				}
			}

			/* Ghidra also folds -2*z into MULT(z, -2) */
			Varnode *z = nullptr;
			if (matchNegMul2(q, z)) {
				if (matchBinOp(p, CPUI_INT_ADD, oa, ob) &&
					matchBinOp(z, CPUI_INT_AND, aa, ab) && matchSamePair(oa, ob, aa, ab)) {
					if (int4 res = rewriteBinOp(data, op, CPUI_INT_XOR, oa, ob)) {
						return res;
					}
				}
				if (matchBinOp(p, CPUI_INT_XOR, xa, xb)) {
					int nz = matchAndNotAll(z, anm);
					for (int k = 0; k < nz; k++) {
						if (matchSamePair(xa, xb, anm[k].pos, anm[k].neg)) {
							if (int4 res = rewriteBinOp(data, op, CPUI_INT_SUB, anm[k].neg, anm[k].pos)) {
								return res;
							}
						}
					}
				}
			}
		}

		return trySimplifyNarySum(op, data);
	}
};

/**
 * \brief Linear MBA simplifications rooted at CPUI_INT_SUB.
 */
class RuleMbaSub : public Rule {
public:
	explicit RuleMbaSub(const string &g) : Rule(g, 0, "deobf_mba_sub") {}
	Rule *clone(const ActionGroupList &grouplist) const override {
		if (!grouplist.contains(getGroup())) {
			return nullptr;
		}
		return new RuleMbaSub(getGroup());
	}
	void getOpList(vector<uint4> &oplist) const override {
		oplist.push_back(CPUI_INT_SUB);
	}
	int4 applyOp(PcodeOp *op, Funcdata &data) override {
		Varnode *p = op->getIn(0);
		Varnode *q = op->getIn(1);
		if (p->getSize() != q->getSize() || p->getSize() <= 0 || p->getSize() > 8) {
			return 0;
		}
		uintb all_ones = calc_mask(p->getSize());
		Varnode *oa = nullptr, *ob = nullptr;
		Varnode *aa = nullptr, *ab = nullptr;
		Varnode *xa = nullptr, *xb = nullptr;
		Varnode *mul_in = nullptr;
		AndNotMatch anm[2];

		/* -(~x) - 1 -> x (handles both CPUI_INT_2COMP and Rule2Comp2Mult's MULT(~x, -1)) */
		Varnode *p_neg = nullptr;
		if (q->isConstant() && (q->getOffset() & all_ones) == 1 && matchNegated(p, p_neg)) {
			Varnode *nx = nullptr;
			if (matchNot(p_neg, nx)) {
				if (int4 res = rewriteCopy(data, op, nx)) {
					return res;
				}
			}
		}

		/* (x | y) - (x & y) -> x ^ y */
		if (matchBinOp(p, CPUI_INT_OR, oa, ob)) {
			if (matchBinOp(q, CPUI_INT_AND, aa, ab) && matchSamePair(oa, ob, aa, ab)) {
				if (int4 res = rewriteBinOp(data, op, CPUI_INT_XOR, oa, ob)) {
					return res;
				}
			}
			/* (x | y) - (x ^ y) -> x & y */
			if (matchBinOp(q, CPUI_INT_XOR, xa, xb) && matchSamePair(oa, ob, xa, xb)) {
				if (int4 res = rewriteBinOp(data, op, CPUI_INT_AND, oa, ob)) {
					return res;
				}
			}
			/* (~x | y) - (~x) -> x & y */
			Varnode *nx_q = nullptr;
			if (matchNot(q, nx_q)) {
				if (vnSame(oa, q)) {
					if (int4 res = rewriteBinOp(data, op, CPUI_INT_AND, nx_q, ob)) {
						return res;
					}
				}
				if (vnSame(ob, q)) {
					if (int4 res = rewriteBinOp(data, op, CPUI_INT_AND, nx_q, oa)) {
						return res;
					}
				}
			}
		}

		/* 2*(x | y) - (x ^ y) -> x + y */
		if (matchMul2(p, mul_in) && matchBinOp(mul_in, CPUI_INT_OR, oa, ob) &&
			matchBinOp(q, CPUI_INT_XOR, xa, xb) && matchSamePair(oa, ob, xa, xb)) {
			if (int4 res = rewriteBinOp(data, op, CPUI_INT_ADD, oa, ob)) {
				return res;
			}
		}

		/* (x + y) - 2*(x & y) -> x ^ y ; (x + y) - (x | y) -> x & y ; (x + y) - (x & y) -> x | y */
		if (matchBinOp(p, CPUI_INT_ADD, oa, ob)) {
			if (matchMul2(q, mul_in) && matchBinOp(mul_in, CPUI_INT_AND, aa, ab) &&
				matchSamePair(oa, ob, aa, ab)) {
				if (int4 res = rewriteBinOp(data, op, CPUI_INT_XOR, oa, ob)) {
					return res;
				}
			}
			if (matchBinOp(q, CPUI_INT_OR, aa, ab) && matchSamePair(oa, ob, aa, ab)) {
				if (int4 res = rewriteBinOp(data, op, CPUI_INT_AND, oa, ob)) {
					return res;
				}
			}
			if (matchBinOp(q, CPUI_INT_AND, aa, ab) && matchSamePair(oa, ob, aa, ab)) {
				if (int4 res = rewriteBinOp(data, op, CPUI_INT_OR, oa, ob)) {
					return res;
				}
			}
		}

		/* (x ^ y) - 2*(~x & y) -> x - y ; (x ^ y) - 2*(x & ~y) -> y - x */
		if (matchBinOp(p, CPUI_INT_XOR, xa, xb) && matchMul2(q, mul_in)) {
			int nz = matchAndNotAll(mul_in, anm);
			for (int k = 0; k < nz; k++) {
				if (matchSamePair(xa, xb, anm[k].pos, anm[k].neg)) {
					if (int4 res = rewriteBinOp(data, op, CPUI_INT_SUB, anm[k].neg, anm[k].pos)) {
						return res;
					}
				}
			}
		}

		/* (~(x & y)) - (~(x | y)) -> x ^ y */
		if (matchNotOfBinOp(p, CPUI_INT_AND, aa, ab) &&
			matchNotOfBinOp(q, CPUI_INT_OR, oa, ob) && matchSamePair(aa, ab, oa, ob)) {
			if (int4 res = rewriteBinOp(data, op, CPUI_INT_XOR, aa, ab)) {
				return res;
			}
		}

		/* (x - ~y) - 1 -> x + y */
		if (q->isConstant() && (q->getOffset() & all_ones) == 1 && matchBinOp(p, CPUI_INT_SUB, oa, ob)) {
			Varnode *ny = nullptr;
			if (matchNot(ob, ny)) {
				if (int4 res = rewriteBinOp(data, op, CPUI_INT_ADD, oa, ny)) {
					return res;
				}
			}
		}

		return trySimplifyNarySum(op, data);
	}
};

/**
 * \brief Bitwise MBA simplifications rooted at CPUI_INT_XOR, CPUI_INT_OR, CPUI_INT_AND, CPUI_INT_NEGATE.
 */
class RuleMbaBitwise : public Rule {
public:
	explicit RuleMbaBitwise(const string &g) : Rule(g, 0, "deobf_mba_bitwise") {}
	Rule *clone(const ActionGroupList &grouplist) const override {
		if (!grouplist.contains(getGroup())) {
			return nullptr;
		}
		return new RuleMbaBitwise(getGroup());
	}
	void getOpList(vector<uint4> &oplist) const override {
		oplist.push_back(CPUI_INT_XOR);
		oplist.push_back(CPUI_INT_OR);
		oplist.push_back(CPUI_INT_AND);
		oplist.push_back(CPUI_INT_NEGATE);
	}
	int4 applyOp(PcodeOp *op, Funcdata &data) override {
		OpCode opc = op->code();
		if (opc == CPUI_INT_NEGATE) {
			Varnode *in0 = op->getIn(0);
			if (!in0 || in0->getSize() <= 0 || in0->getSize() > 8) {
				return 0;
			}
			/* De Morgan: ~(~x | ~y) -> x & y ; ~(~x & ~y) -> x | y */
			Varnode *a = nullptr, *b = nullptr;
			Varnode *nx = nullptr, *ny = nullptr;
			if (matchBinOp(in0, CPUI_INT_OR, a, b) && matchNot(a, nx) && matchNot(b, ny)) {
				if (int4 res = rewriteUnaryToBinOp(data, op, CPUI_INT_AND, nx, ny)) {
					return res;
				}
			}
			if (matchBinOp(in0, CPUI_INT_AND, a, b) && matchNot(a, nx) && matchNot(b, ny)) {
				if (int4 res = rewriteUnaryToBinOp(data, op, CPUI_INT_OR, nx, ny)) {
					return res;
				}
			}
			return 0;
		}
		Varnode *lhs = op->getIn(0);
		Varnode *rhs = op->getIn(1);
		if (lhs->getSize() != rhs->getSize() || lhs->getSize() <= 0 || lhs->getSize() > 8) {
			return 0;
		}
		const Varnode *sides[2][2] = { { lhs, rhs }, { rhs, lhs } };

		if (opc == CPUI_INT_XOR) {
			/* De Morgan when outer ~ is represented as XOR with all-ones:
			 * (~x | ~y) ^ -1 -> x & y ; (~x & ~y) ^ -1 -> x | y */
			uintb all_ones = calc_mask(lhs->getSize());
			for (int s = 0; s < 2; s++) {
				Varnode *p = const_cast<Varnode *>(sides[s][0]);
				Varnode *q = const_cast<Varnode *>(sides[s][1]);
				if (q->isConstant() && (q->getOffset() & all_ones) == all_ones) {
					Varnode *a = nullptr, *b = nullptr;
					Varnode *nx = nullptr, *ny = nullptr;
					if (matchBinOp(p, CPUI_INT_OR, a, b) && matchNot(a, nx) && matchNot(b, ny)) {
						if (int4 res = rewriteBinOp(data, op, CPUI_INT_AND, nx, ny)) {
							return res;
						}
					}
					if (matchBinOp(p, CPUI_INT_AND, a, b) && matchNot(a, nx) && matchNot(b, ny)) {
						if (int4 res = rewriteBinOp(data, op, CPUI_INT_OR, nx, ny)) {
							return res;
						}
					}
				}
			}
			/* (~x) ^ (~y) -> x ^ y */
			Varnode *nx = nullptr, *ny = nullptr;
			if (matchNot(lhs, nx) && matchNot(rhs, ny)) {
				if (int4 res = rewriteBinOp(data, op, CPUI_INT_XOR, nx, ny)) {
					return res;
				}
			}
			for (int s = 0; s < 2; s++) {
				Varnode *p = const_cast<Varnode *>(sides[s][0]);
				Varnode *q = const_cast<Varnode *>(sides[s][1]);
				/* (x | y) ^ (x & y) -> x ^ y */
				Varnode *oa = nullptr, *ob = nullptr, *aa = nullptr, *ab = nullptr;
				if (matchBinOp(p, CPUI_INT_OR, oa, ob) && matchBinOp(q, CPUI_INT_AND, aa, ab) &&
					matchSamePair(oa, ob, aa, ab)) {
					if (int4 res = rewriteBinOp(data, op, CPUI_INT_XOR, oa, ob)) {
						return res;
					}
				}
			}
			/* (x & ~y) ^ (~x & y) -> x ^ y */
			AndNotMatch m1[2], m2[2];
			int n1 = matchAndNotAll(lhs, m1);
			int n2 = matchAndNotAll(rhs, m2);
			for (int i = 0; i < n1; i++) {
				for (int j = 0; j < n2; j++) {
					if (vnSame(m1[i].pos, m2[j].neg) && vnSame(m1[i].neg, m2[j].pos)) {
						if (int4 res = rewriteBinOp(data, op, CPUI_INT_XOR, m1[i].pos, m1[i].neg)) {
							return res;
						}
					}
				}
			}
			return 0;
		}

		if (opc == CPUI_INT_OR) {
			/* (x & ~y) | (~x & y) -> x ^ y */
			AndNotMatch m1[2], m2[2];
			int n1 = matchAndNotAll(lhs, m1);
			int n2 = matchAndNotAll(rhs, m2);
			for (int i = 0; i < n1; i++) {
				for (int j = 0; j < n2; j++) {
					if (vnSame(m1[i].pos, m2[j].neg) && vnSame(m1[i].neg, m2[j].pos)) {
						if (int4 res = rewriteBinOp(data, op, CPUI_INT_XOR, m1[i].pos, m1[i].neg)) {
							return res;
						}
					}
				}
			}
			for (int s = 0; s < 2; s++) {
				Varnode *p = const_cast<Varnode *>(sides[s][0]);
				Varnode *q = const_cast<Varnode *>(sides[s][1]);
				/* (x ^ y) | (x & y) -> x | y */
				Varnode *xa = nullptr, *xb = nullptr, *aa = nullptr, *ab = nullptr;
				if (matchBinOp(p, CPUI_INT_XOR, xa, xb) && matchBinOp(q, CPUI_INT_AND, aa, ab) &&
					matchSamePair(xa, xb, aa, ab)) {
					if (int4 res = rewriteBinOp(data, op, CPUI_INT_OR, xa, xb)) {
						return res;
					}
				}
				/* (x ^ y) | y -> x | y */
				if (matchBinOp(p, CPUI_INT_XOR, xa, xb)) {
					if (vnSame(xb, q)) {
						if (int4 res = rewriteBinOp(data, op, CPUI_INT_OR, xa, xb)) {
							return res;
						}
					}
					if (vnSame(xa, q)) {
						if (int4 res = rewriteBinOp(data, op, CPUI_INT_OR, xb, xa)) {
							return res;
						}
					}
				}
			}
			return 0;
		}

		if (opc == CPUI_INT_AND) {
			for (int s = 0; s < 2; s++) {
				Varnode *p = const_cast<Varnode *>(sides[s][0]);
				Varnode *q = const_cast<Varnode *>(sides[s][1]);
				/* ~(x & y) & (x | y) -> x ^ y */
				Varnode *aa = nullptr, *ab = nullptr, *oa = nullptr, *ob = nullptr;
				if (matchNotOfBinOp(p, CPUI_INT_AND, aa, ab) &&
					matchBinOp(q, CPUI_INT_OR, oa, ob) && matchSamePair(aa, ab, oa, ob)) {
					if (int4 res = rewriteBinOp(data, op, CPUI_INT_XOR, aa, ab)) {
						return res;
					}
				}
				/* (~(x ^ y)) & (x | y) -> x & y */
				if (matchNotOfBinOp(p, CPUI_INT_XOR, aa, ab) &&
					matchBinOp(q, CPUI_INT_OR, oa, ob) && matchSamePair(aa, ab, oa, ob)) {
					if (int4 res = rewriteBinOp(data, op, CPUI_INT_AND, aa, ab)) {
						return res;
					}
				}
			}
			return 0;
		}

		return 0;
	}
};

} // namespace

void appendMbaRules(std::vector<Rule *> &out) {
	out.push_back(new RuleMbaAdd("analysis"));
	out.push_back(new RuleMbaSub("analysis"));
	out.push_back(new RuleMbaBitwise("analysis"));
}

void registerMbaRules(ActionPool *pool) {
	if (!pool) {
		return;
	}
	pool->addRule(new RuleMbaAdd("analysis"));
	pool->addRule(new RuleMbaSub("analysis"));
	pool->addRule(new RuleMbaBitwise("analysis"));
}

} // namespace rz_ghidra_deobf
