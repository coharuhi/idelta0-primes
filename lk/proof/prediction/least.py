"""Finite minimization by an ordinary bounded induction."""
from common import *


def prior(F, x, z):
    return Ball(z, x, -F(z))


def first(F, x, z):
    return AND(F(x), prior(F, x, z))


def minimal(F, M, x, z):
    # For every bounded formula F, write out a derivation of the implication.
    k, y = V(480), V(481)
    assert len({k, y, x, z}) == 4
    premise = Bex(x, M, F(x))
    goal = Bex(x, M, first(F, x, z))

    def I(t):
        return Ball(y, t, IF(LT(y, M), -F(y)))

    def wrap(t, end):
        return gen(y, intros([LT(y, t), LT(y, M)], end))
    start = wrap(W.Z, absurd(hyp(LT(y, W.Z)), pa(5, y), -F(y)))
    ih = hyp(I(k))
    ly = hyp(LT(y, M))

    def last(eq):
        lz = hyp(LT(z, y))
        bad = use(inst(ih, z, H(eq, lz)), lt_trans(lz, ly))
        prev = gen(z, intro(lz.f, bad))
        answer = give(goal, y, ly, pair(hyp(F(y)), prev))
        return prove_by_contra(F(y), answer, hyp(-goal))
    old = use(inst(ih, y, hyp(LT(y, k))), ly)
    new = cases(use(at(D.last, y, k), hyp(LT(y, suc(k)))), old, last(hyp(EQ(y, k))))
    no = at(induction(k, I(k), start, wrap(suc(k), new)), M)

    def contradiction_(bound, exists):
        return prove_by_contra(-goal, exists, use(inst(no, y, bound), bound))
    return intro(premise, get(hyp(premise), y, contradiction_))


def equal(x, y, px, py, init_x, init_y):
    return tri(x, y, lambda lt: absurd(px, inst(init_y, x, lt), EQ(x, y)), lambda e: e,
               lambda lt: absurd(py, inst(init_x, y, lt), EQ(x, y)))
