"""Pay the union bound for all grid points using one large field.
This is the numerical margin only. No probabilistic estimate is assumed."""
from common import *
import layout as G, coordinates as C, polynomial as P, stride as T, room as F
import smooth as S, sys


def prove():
    h = F.h
    ph = hyp(LT(W.Z, h))
    x = twice(h)
    p = twice_pos(ph)
    q, pred, D0 = V(1760), V(1761), V(3942)
    xx = [x]
    pos = [p]
    for j in range(10):
        xx.append(F.sq(xx[-1]))
        pos.append(F.pprod(pos[-1], pos[-1]))
    grow = [D.factor(pos[j], xx[j]) for j in range(10)]

    def inc(a, b):
        return F.ladder(xx[a], grow[a:b], b - a)
    v = V(3940)

    def powers(j):
        return at(gen(v, P.identity_eq(T.power(v, 2**j), F.nest(v, F.sq, j))), x)
    p2 = twice_pos(pa(6))
    p4 = twice_pos(p2)
    two = plus_bounds(use(pa(7, h), ph), use(pa(7, h), ph))
    ge = left(S.prod2(F.two), F.square_le(two, p2, p))
    ge8 = le_le(ge, inc(1, 3))
    Q = T.capacity(h)
    eq = powers(3)
    power_pos = H(flip(eq), pos[3])
    small = left(flip(lift(eq, lambda t: mul(F.four, t))), D.times_r(ge8, pos[3]))
    order = le_le(ge8, right(flip(eq), pa(15, xx[3])))
    at_least_4 = right(pa(12, T.power(x, 8), F.four), D.factor(power_pos, F.four))
    eight = twice(F.four)
    eight_le = left(S.prod2(F.four), right(pa(12, T.power(x, 8), F.four),
              D.times_r(le_le(D.in_sum(F.two, F.two), order), p4)))
    posQ = lt_le(p4, at_least_4)
    strict = hyp(LT(suc(G.degree(x)), Q))
    below = weak_lt(lt_trans(at(D.gt, G.degree(x)), strict))
    cost = add(eight, twice(G.degree(x)))
    init = plus_bounds(le_le(eight_le, D.in_sum(Q, Q)), plus_bounds(below, below))
    pay = at(gen(v, P.identity_eq(twice(twice(v)), mul(F.four, v))), Q)
    coeff = le_le(right(pay, init), D.times_r(at_least_4, posQ))
    coeff = le_le(coeff, F.square_le(small, posQ, pos[4]))
    # The grid has at most x^64 points.
    side = suc(x)
    ssmall = le_le(D.plus_l(x, use(pa(7, x), p)), left(S.prod2(x), D.times_r(two, p)))
    pv = pa(6)
    vol = pa(15, W.O)
    for _ in range(32):
        nxt = le_le(D.times_r(ssmall, pv), D.times_l(pos[1], vol))
        vol = right(pa(11, x, x, D.data(vol)[0]), nxt)
        pv = F.pprod(at(D.zgt, x), pv)
    volume = right(powers(6), vol)
    # First pay the grid size and the coefficient together.
    lim = hyp(LE(xx[10], q))
    canonical = hyp(EQ(q, suc(pred)))
    dp = hyp(LT(W.Z, D0))
    db = hyp(LE(D0, xx[8]))
    d2 = F.square_le(db, dp, pos[8])
    pc = lt_le(twice_pos(p4), D.in_sum(eight, twice(G.degree(x))))
    previous = le_le(D.times_r(volume, pc), D.times_l(pos[6], le_le(coeff, grow[5])))
    # Volume times coefficient <= x^128 < x^512.
    # Strictly more than one unit of slack is needed for q-1.
    floor = mul(C.volume(side), cost)
    raised = le_le(D.times_r(previous, F.pprod(dp, dp)), D.times_l(pos[7], d2))
    plus = le_le(D.add_r(raised, W.O), D.plus_l(mul(xx[7], xx[9]), use(pa(7, mul(xx[7], xx[9])), F.pprod(pos[7], pos[9]))))
    two7 = le_le(two, inc(0, 7))
    twice7 = le_le(left(S.prod2(xx[7]), D.times_r(two7, pos[7])), pa(15, xx[8]))
    one_less = lt_le(H(flip(S.prod2(xx[8])), add_pos_left(xx[8], pos[8])),
                   D.times_r(le_le(two, inc(0, 8)), pos[8]))
    factor = le_lt(twice7, one_less)
    dist = flip(distribute_right(xx[7], xx[7], xx[9]))
    under = le_lt(right(dist, plus), D.mul_lt(factor, pos[9]))
    less = use(at(D.pred, mul(floor, F.sq(D0)), pred), H(canonical, lt_le(under, lim)))
    eq = pa(11, C.volume(side), cost, F.sq(D0))
    margin = L(eq, less)
    result = gens([q, pred, D0], intros([lim.f, canonical.f, dp.f, db.f], margin))
    return gen(h, intros([ph.f, strict.f], pair(le_le(small, inc(4, 10)), result)))


if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    F.init(sys.argv[1])
    W.finish(prove())
