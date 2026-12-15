"""The branch size Q fits the field search, and its square fits a depth-16 count."""
from common import *
import room as R, polynomial as P, smooth as S


def power(x, n):
    return R.nest(W.O, lambda a: mul(x, a), n)


def capacity(h):
    return R.capacity(twice(h))


def bounds(h, height, ph, credit):
    # x=2h. Q=4 x^8. First show x+1 < Q <= x^16.
    a = twice(h)
    p = twice_pos(ph)
    p2 = twice_pos(pa(6))
    p4 = twice_pos(p2)
    lo = plus_bounds(use(pa(7, h), ph), use(pa(7, h), ph))
    ge = left(S.prod2(R.two), R.square_le(lo, p2, p))
    powers = [a]
    pos = [p]
    for j in range(10):
        powers.append(R.sq(powers[-1]))
        pos.append(R.pprod(pos[-1], pos[-1]))
    grow = [D.factor(pos[j], powers[j]) for j in range(10)]
    up = le_le(ge, le_le(grow[1], grow[2]))
    v = V(1830)
    # P only expands the identities for one variable.
    to8 = gen(v, P.identity_eq(power(v, 8), R.nest(v, R.sq, 3)))
    to16 = gen(v, P.identity_eq(R.sq(power(v, 8)), power(v, 16)))
    eq8 = at(to8, a)
    upper = left(flip(lift(eq8, lambda t: mul(R.four, t))), D.times_r(up, pos[3]))
    cap = le_le(upper, R.ladder(powers[4], grow[4:], 6))
    smaller = right(flip(eq8), R.ladder(a, grow, 3))
    strict = D.add_l(a, le_lt(use(pa(7, h), ph), add_pos_left(h, ph)))
    beyond = lt_le(lt_trans(strict, L(S.prod2(a), D.mul_lt(add_pos_left(R.two, p2), p))),
                 D.times_l(p4, smaller))
    # H >= 9^12*x >= 2*x. Q <= (2x)^8 by paying for two factors.
    nine = R.nine
    pnine = at(D.zgt, W.expr[nine][1])
    seven = R.nest(W.O, lambda y: suc(y), 6)
    two9 = right(P.identity_eq(add(R.two, seven), nine), D.in_sum(R.two, seven))
    factor = left(S.prod2(a), D.times_r(two9, p))
    r = mul(nine, a)
    for _ in range(11):
        factor = le_le(factor, D.factor(pnine, r))
        r = mul(nine, r)
    toH = le_le(factor, credit)
    width = le_le(D.in_sum(a, a), toH)
    x = twice(a)
    px = twice_pos(p)
    eq = gen(v, P.identity_eq(capacity0(v), mul(R.sq(twice(v)), power(v, 6))))
    pre = at(eq, a)
    px2 = R.pprod(px, px)
    lhs = pa(15, W.O)
    pr = pa(6)
    # a^6 <= (2a)^6
    for _ in range(6):
        lhs = le_le(D.times_r(D.in_sum(a, a), pr), D.times_l(px, lhs))
        pr = R.pprod(p, pr)
    to_x = left(flip(pre), D.times_l(px2, lhs))
    eq2 = gen(v, P.identity_eq(mul(R.sq(v), power(v, 6)), power(v, 8)))
    to_x = right(at(eq2, x), to_x)
    above = lt_le(px, toH)
    span = pa(15, W.O)
    pr = pa(6)
    for _ in range(8):
        span = le_le(D.times_r(toH, pr), D.times_l(above, span))
        pr = R.pprod(px, pr)
    Q = capacity(h)
    low = le_lt(pa(5, suc(a)), beyond)
    high = le_le(to_x, span)
    fits = right(at(to16, height), R.square_le(high, low, lt_le(low, high)))
    return pack(width, beyond, cap, fits)


def capacity0(x):
    return mul(R.four, power(x, 8))


def theorem():
    h, Ht = R.h, R.variables[0]
    hpos = hyp(LT(W.Z, h))
    credit = hyp(LE(R.extra(twice(h)), Ht))
    return gens([h, Ht], intros([hpos.f, credit.f], bounds(h, Ht, hpos, credit)))


if __name__ == '__main__':
    import sys
    R.init(sys.argv[1])
    W.finish(theorem())
