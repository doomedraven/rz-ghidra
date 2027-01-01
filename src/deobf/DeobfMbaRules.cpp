// SPDX-FileCopyrightText: 2026 RizinOrg <info@rizin.re>
// SPDX-License-Identifier: LGPL-3.0-or-later

/**
 * \file
 * \brief Clean-room algebraic MBA simplification rules on Ghidra SSA P-code
 */

#include "DeobfMbaRules.h"

#include <op.hh>
#include <varnode.hh>

using namespace ghidra;

namespace rz_ghidra_deobf {

namespace {

static bool vnSame(const Varnode *a, const Varnode *b) {
	if (a == b) {
		return true;
	}
	if (!a || !b || a->getSize() != b->getSize()) {
		return false;
	}
	if (a->isConstant() && b->isConstant()) {
		return a->getOffset() == b->getOffset();
	}
	return false;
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
	if (def->code() == CPUI_INT_MULT) {
		if (def->getIn(1)->isConstant() && def->getIn(1)->getOffset() == 2) {
			inner = def->getIn(0);
			return inner->getSize() == vn->getSize();
		}
		if (def->getIn(0)->isConstant() && def->getIn(0)->getOffset() == 2) {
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
 * \brief Match (pos & ~neg) in either operand order.
 */
static bool matchAndNot(Varnode *vn, Varnode *&pos, Varnode *&neg) {
	Varnode *a = nullptr;
	Varnode *b = nullptr;
	if (!matchBinOp(vn, CPUI_INT_AND, a, b)) {
		return false;
	}
	Varnode *inner = nullptr;
	if (matchNot(b, inner)) {
		pos = a;
		neg = inner;
		return true;
	}
	if (matchNot(a, inner)) {
		pos = b;
		neg = inner;
		return true;
	}
	return false;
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

static Varnode *safeCloneInput(Funcdata &data, Varnode *vn) {
	if (!vn) {
		return nullptr;
	}
	if (vn->isConstant()) {
		return data.newConstant(vn->getSize(), vn->getOffset());
	}
	if (vn->isFree()) {
		return nullptr;
	}
	return vn;
}

static int4 rewriteBinOp(Funcdata &data, PcodeOp *op, OpCode new_opc, Varnode *a, Varnode *b) {
	Varnode *na = safeCloneInput(data, a);
	Varnode *nb = safeCloneInput(data, b);
	if (!na || !nb) {
		return 0;
	}
	data.opSetOpcode(op, new_opc);
	data.opSetInput(op, na, 0);
	data.opSetInput(op, nb, 1);
	return 1;
}

static int4 rewriteUnaryToBinOp(Funcdata &data, PcodeOp *op, OpCode new_opc, Varnode *a, Varnode *b) {
	Varnode *na = safeCloneInput(data, a);
	Varnode *nb = safeCloneInput(data, b);
	if (!na || !nb) {
		return 0;
	}
	data.opSetOpcode(op, new_opc);
	data.opSetInput(op, na, 0);
	data.opInsertInput(op, nb, 1);
	return 1;
}

static int4 rewriteCopy(Funcdata &data, PcodeOp *op, Varnode *src) {
	Varnode *nsrc = safeCloneInput(data, src);
	if (!nsrc) {
		return 0;
	}
	data.opSetOpcode(op, CPUI_COPY);
	data.opRemoveInput(op, 1);
	data.opSetInput(op, nsrc, 0);
	return 1;
}

static int4 rewriteUnary(Funcdata &data, PcodeOp *op, OpCode new_opc, Varnode *src) {
	Varnode *nsrc = safeCloneInput(data, src);
	if (!nsrc) {
		return 0;
	}
	data.opSetOpcode(op, new_opc);
	data.opRemoveInput(op, 1);
	data.opSetInput(op, nsrc, 0);
	return 1;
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
 * - (x ^ y) + (x & ~y)    -> (x | y) - ... (not simpler, omitted)
 * - (x - 2*(~x & y)) etc. handled in RuleMbaSub / negative addends
 * - (x ^ y) + (-2*(~x & y)) -> x - y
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
			if (q->isConstant() && q->getOffset() == 1 && matchNot(p, nx)) {
				Varnode *neg_x = nullptr;
				if (matchNegated(nx, neg_x)) {
					return rewriteCopy(data, op, neg_x);
				}
				return rewriteUnary(data, op, CPUI_INT_2COMP, nx);
			}

			/* -(~x) + (-1) -> x */
			Varnode *p_neg = nullptr;
			if (q->isConstant() && (q->getOffset() & all_ones) == all_ones &&
				matchNegated(p, p_neg) && matchNot(p_neg, nx)) {
				return rewriteCopy(data, op, nx);
			}

			/* (x + ~y) + 1 -> x - y */
			if (q->isConstant() && q->getOffset() == 1) {
				Varnode *a = nullptr;
				Varnode *b = nullptr;
				if (matchBinOp(p, CPUI_INT_ADD, a, b)) {
					Varnode *ny = nullptr;
					if (matchNot(b, ny)) {
						return rewriteBinOp(data, op, CPUI_INT_SUB, a, ny);
					}
					if (matchNot(a, ny)) {
						return rewriteBinOp(data, op, CPUI_INT_SUB, b, ny);
					}
				}
			}

			/* (x ^ y) + 2*(x & y) -> x + y */
			Varnode *xa = nullptr, *xb = nullptr;
			Varnode *mul_in = nullptr;
			if (matchBinOp(p, CPUI_INT_XOR, xa, xb) && matchMul2(q, mul_in)) {
				Varnode *aa = nullptr, *ab = nullptr;
				if (matchBinOp(mul_in, CPUI_INT_AND, aa, ab) && matchSamePair(xa, xb, aa, ab)) {
					return rewriteBinOp(data, op, CPUI_INT_ADD, xa, xb);
				}
			}

			/* (x | y) + (x & y) -> x + y */
			Varnode *oa = nullptr, *ob = nullptr;
			Varnode *aa = nullptr, *ab = nullptr;
			if (matchBinOp(p, CPUI_INT_OR, oa, ob) && matchBinOp(q, CPUI_INT_AND, aa, ab) &&
				matchSamePair(oa, ob, aa, ab)) {
				return rewriteBinOp(data, op, CPUI_INT_ADD, oa, ob);
			}

			/* (x ^ y) + (x & y) -> x | y */
			if (matchBinOp(p, CPUI_INT_XOR, xa, xb) && matchBinOp(q, CPUI_INT_AND, aa, ab) &&
				matchSamePair(xa, xb, aa, ab)) {
				return rewriteBinOp(data, op, CPUI_INT_OR, xa, xb);
			}

			/* (x & ~y) + y -> x | y */
			Varnode *pos = nullptr, *neg = nullptr;
			if (matchAndNot(p, pos, neg) && vnSame(neg, q)) {
				return rewriteBinOp(data, op, CPUI_INT_OR, pos, neg);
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
						return rewriteBinOp(data, op, CPUI_INT_XOR, oa, ob);
					}
					if (matchBinOp(neg_in, CPUI_INT_XOR, xa, xb) && matchSamePair(oa, ob, xa, xb)) {
						return rewriteBinOp(data, op, CPUI_INT_AND, oa, ob);
					}
					/* (~x | y) + (-(~x)) -> x & y */
					Varnode *nx_neg = nullptr;
					if (matchNot(neg_in, nx_neg)) {
						if (vnSame(oa, neg_in)) {
							return rewriteBinOp(data, op, CPUI_INT_AND, nx_neg, ob);
						}
						if (vnSame(ob, neg_in)) {
							return rewriteBinOp(data, op, CPUI_INT_AND, nx_neg, oa);
						}
					}
				}
				if (matchBinOp(p, CPUI_INT_ADD, oa, ob)) {
					if (matchMul2(neg_in, mul_in) && matchBinOp(mul_in, CPUI_INT_AND, aa, ab) &&
						matchSamePair(oa, ob, aa, ab)) {
						return rewriteBinOp(data, op, CPUI_INT_XOR, oa, ob);
					}
					if (matchBinOp(neg_in, CPUI_INT_OR, aa, ab) && matchSamePair(oa, ob, aa, ab)) {
						return rewriteBinOp(data, op, CPUI_INT_AND, oa, ob);
					}
					if (matchBinOp(neg_in, CPUI_INT_AND, aa, ab) && matchSamePair(oa, ob, aa, ab)) {
						return rewriteBinOp(data, op, CPUI_INT_OR, oa, ob);
					}
				}
				if (matchBinOp(p, CPUI_INT_XOR, xa, xb) && matchMul2(neg_in, mul_in) &&
					matchAndNot(mul_in, pos, neg) && matchSamePair(xa, xb, pos, neg)) {
					/* (x ^ y) - 2*(y & ~x) -> x - y */
					return rewriteBinOp(data, op, CPUI_INT_SUB, neg, pos);
				}
				/* 2*(x | y) + (-(x ^ y)) -> x + y */
				if (matchMul2(p, mul_in) && matchBinOp(mul_in, CPUI_INT_OR, oa, ob) &&
					matchBinOp(neg_in, CPUI_INT_XOR, xa, xb) && matchSamePair(oa, ob, xa, xb)) {
					return rewriteBinOp(data, op, CPUI_INT_ADD, oa, ob);
				}
			}

			/* Ghidra also folds -2*z into MULT(z, -2) */
			if (q->isWritten() && q->getDef()->code() == CPUI_INT_MULT) {
				uintb mask = calc_mask(q->getSize());
				uintb neg2 = (static_cast<uintb>(-2LL)) & mask;
				Varnode *m0 = q->getDef()->getIn(0);
				Varnode *m1 = q->getDef()->getIn(1);
				Varnode *z = nullptr;
				if (m1->isConstant() && (m1->getOffset() & mask) == neg2) {
					z = m0;
				} else if (m0->isConstant() && (m0->getOffset() & mask) == neg2) {
					z = m1;
				}
				if (z) {
					if (matchBinOp(p, CPUI_INT_ADD, oa, ob) &&
						matchBinOp(z, CPUI_INT_AND, aa, ab) && matchSamePair(oa, ob, aa, ab)) {
						return rewriteBinOp(data, op, CPUI_INT_XOR, oa, ob);
					}
					if (matchBinOp(p, CPUI_INT_XOR, xa, xb) &&
						matchAndNot(z, pos, neg) && matchSamePair(xa, xb, pos, neg)) {
						return rewriteBinOp(data, op, CPUI_INT_SUB, neg, pos);
					}
				}
			}
		}
		return 0;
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
		Varnode *oa = nullptr, *ob = nullptr;
		Varnode *aa = nullptr, *ab = nullptr;
		Varnode *xa = nullptr, *xb = nullptr;
		Varnode *mul_in = nullptr;
		Varnode *pos = nullptr, *neg = nullptr;

		/* -(~x) - 1 -> x */
		if (q->isConstant() && q->getOffset() == 1 &&
			p->isWritten() && p->getDef()->code() == CPUI_INT_2COMP) {
			Varnode *nx = nullptr;
			if (matchNot(p->getDef()->getIn(0), nx)) {
				return rewriteCopy(data, op, nx);
			}
		}

		/* (x | y) - (x & y) -> x ^ y */
		if (matchBinOp(p, CPUI_INT_OR, oa, ob)) {
			if (matchBinOp(q, CPUI_INT_AND, aa, ab) && matchSamePair(oa, ob, aa, ab)) {
				return rewriteBinOp(data, op, CPUI_INT_XOR, oa, ob);
			}
			/* (x | y) - (x ^ y) -> x & y */
			if (matchBinOp(q, CPUI_INT_XOR, xa, xb) && matchSamePair(oa, ob, xa, xb)) {
				return rewriteBinOp(data, op, CPUI_INT_AND, oa, ob);
			}
			/* (~x | y) - (~x) -> x & y */
			Varnode *nx_q = nullptr;
			if (matchNot(q, nx_q)) {
				if (vnSame(oa, q)) {
					return rewriteBinOp(data, op, CPUI_INT_AND, nx_q, ob);
				}
				if (vnSame(ob, q)) {
					return rewriteBinOp(data, op, CPUI_INT_AND, nx_q, oa);
				}
			}
		}

		/* 2*(x | y) - (x ^ y) -> x + y */
		if (matchMul2(p, mul_in) && matchBinOp(mul_in, CPUI_INT_OR, oa, ob) &&
			matchBinOp(q, CPUI_INT_XOR, xa, xb) && matchSamePair(oa, ob, xa, xb)) {
			return rewriteBinOp(data, op, CPUI_INT_ADD, oa, ob);
		}

		/* (x + y) - 2*(x & y) -> x ^ y ; (x + y) - (x | y) -> x & y ; (x + y) - (x & y) -> x | y */
		if (matchBinOp(p, CPUI_INT_ADD, oa, ob)) {
			if (matchMul2(q, mul_in) && matchBinOp(mul_in, CPUI_INT_AND, aa, ab) &&
				matchSamePair(oa, ob, aa, ab)) {
				return rewriteBinOp(data, op, CPUI_INT_XOR, oa, ob);
			}
			if (matchBinOp(q, CPUI_INT_OR, aa, ab) && matchSamePair(oa, ob, aa, ab)) {
				return rewriteBinOp(data, op, CPUI_INT_AND, oa, ob);
			}
			if (matchBinOp(q, CPUI_INT_AND, aa, ab) && matchSamePair(oa, ob, aa, ab)) {
				return rewriteBinOp(data, op, CPUI_INT_OR, oa, ob);
			}
		}

		/* (x ^ y) - 2*(~x & y) -> x - y ; (x ^ y) - 2*(x & ~y) -> y - x */
		if (matchBinOp(p, CPUI_INT_XOR, xa, xb) && matchMul2(q, mul_in) &&
			matchAndNot(mul_in, pos, neg) && matchSamePair(xa, xb, pos, neg)) {
			return rewriteBinOp(data, op, CPUI_INT_SUB, neg, pos);
		}

		/* (~(x & y)) - (~(x | y)) -> x ^ y */
		if (matchNotOfBinOp(p, CPUI_INT_AND, aa, ab) &&
			matchNotOfBinOp(q, CPUI_INT_OR, oa, ob) && matchSamePair(aa, ab, oa, ob)) {
			return rewriteBinOp(data, op, CPUI_INT_XOR, aa, ab);
		}

		/* (x - ~y) - 1 -> x + y */
		if (q->isConstant() && q->getOffset() == 1 && matchBinOp(p, CPUI_INT_SUB, oa, ob)) {
			Varnode *ny = nullptr;
			if (matchNot(ob, ny)) {
				return rewriteBinOp(data, op, CPUI_INT_ADD, oa, ny);
			}
		}

		return 0;
	}
};

/**
 * \brief Bitwise MBA simplifications rooted at CPUI_INT_XOR, CPUI_INT_OR, CPUI_INT_AND.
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
				return rewriteUnaryToBinOp(data, op, CPUI_INT_AND, nx, ny);
			}
			if (matchBinOp(in0, CPUI_INT_AND, a, b) && matchNot(a, nx) && matchNot(b, ny)) {
				return rewriteUnaryToBinOp(data, op, CPUI_INT_OR, nx, ny);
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
						return rewriteBinOp(data, op, CPUI_INT_AND, nx, ny);
					}
					if (matchBinOp(p, CPUI_INT_AND, a, b) && matchNot(a, nx) && matchNot(b, ny)) {
						return rewriteBinOp(data, op, CPUI_INT_OR, nx, ny);
					}
				}
			}
			/* (~x) ^ (~y) -> x ^ y */
			Varnode *nx = nullptr, *ny = nullptr;
			if (matchNot(lhs, nx) && matchNot(rhs, ny)) {
				return rewriteBinOp(data, op, CPUI_INT_XOR, nx, ny);
			}
			for (int s = 0; s < 2; s++) {
				Varnode *p = const_cast<Varnode *>(sides[s][0]);
				Varnode *q = const_cast<Varnode *>(sides[s][1]);
				/* (x | y) ^ (x & y) -> x ^ y */
				Varnode *oa = nullptr, *ob = nullptr, *aa = nullptr, *ab = nullptr;
				if (matchBinOp(p, CPUI_INT_OR, oa, ob) && matchBinOp(q, CPUI_INT_AND, aa, ab) &&
					matchSamePair(oa, ob, aa, ab)) {
					return rewriteBinOp(data, op, CPUI_INT_XOR, oa, ob);
				}
			}
			/* (x & ~y) ^ (~x & y) -> x ^ y */
			Varnode *p1 = nullptr, *n1 = nullptr, *p2 = nullptr, *n2 = nullptr;
			if (matchAndNot(lhs, p1, n1) && matchAndNot(rhs, p2, n2) &&
				vnSame(p1, n2) && vnSame(n1, p2)) {
				return rewriteBinOp(data, op, CPUI_INT_XOR, p1, n1);
			}
			return 0;
		}

		if (opc == CPUI_INT_OR) {
			/* (x & ~y) | (~x & y) -> x ^ y */
			Varnode *p1 = nullptr, *n1 = nullptr, *p2 = nullptr, *n2 = nullptr;
			if (matchAndNot(lhs, p1, n1) && matchAndNot(rhs, p2, n2) &&
				vnSame(p1, n2) && vnSame(n1, p2)) {
				return rewriteBinOp(data, op, CPUI_INT_XOR, p1, n1);
			}
			for (int s = 0; s < 2; s++) {
				Varnode *p = const_cast<Varnode *>(sides[s][0]);
				Varnode *q = const_cast<Varnode *>(sides[s][1]);
				/* (x ^ y) | (x & y) -> x | y */
				Varnode *xa = nullptr, *xb = nullptr, *aa = nullptr, *ab = nullptr;
				if (matchBinOp(p, CPUI_INT_XOR, xa, xb) && matchBinOp(q, CPUI_INT_AND, aa, ab) &&
					matchSamePair(xa, xb, aa, ab)) {
					return rewriteBinOp(data, op, CPUI_INT_OR, xa, xb);
				}
				/* (x ^ y) | y -> x | y */
				if (matchBinOp(p, CPUI_INT_XOR, xa, xb)) {
					if (vnSame(xb, q)) {
						return rewriteBinOp(data, op, CPUI_INT_OR, xa, xb);
					}
					if (vnSame(xa, q)) {
						return rewriteBinOp(data, op, CPUI_INT_OR, xb, xa);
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
					return rewriteBinOp(data, op, CPUI_INT_XOR, aa, ab);
				}
				/* (x & y) & x -> x & y (already in Ghidra, skip); (x ^ y) & (~x) -> ~x & y */
				/* (~(x ^ y)) & (x | y) -> x & y */
				if (matchNotOfBinOp(p, CPUI_INT_XOR, aa, ab) &&
					matchBinOp(q, CPUI_INT_OR, oa, ob) && matchSamePair(aa, ab, oa, ob)) {
					return rewriteBinOp(data, op, CPUI_INT_AND, aa, ab);
				}
			}
			return 0;
		}

		return 0;
	}
};

} // namespace

void registerMbaRules(ActionPool *pool) {
	if (!pool) {
		return;
	}
	pool->addRule(new RuleMbaAdd("deobf_mba"));
	pool->addRule(new RuleMbaSub("deobf_mba"));
	pool->addRule(new RuleMbaBitwise("deobf_mba"));
}

} // namespace rz_ghidra_deobf
