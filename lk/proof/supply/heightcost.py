"""Price the four advice digits using only a finite descent of ranks."""
from common import *
import ranks as R0, smooth as S, polynomial as PN
from field import vv
import sys
depth = 19


def power(b, k):
    for _ in range(k):
        b = mul(b, b)
    return b


def threshold():
    k = W.O
    for _ in range(depth):
        k = twice(k)
    return k


def request(a):
    return add(mul(a, a), power(threshold(), depth))


def descent():
    # A shift by 2^j in the rank index removes a factor B^(2^j).
    i, x, g, u, v = vv(1805, 5)
    b, m = R0.B, R0.m
    k, P = W.O, b
    rule = R0.predecessor(True)
    for _ in range(depth):
        top = add(i, twice(k))
        guard = hyp(LT(top, m))
        seen = hyp(R0.rank(top, x))
        associate = flip(pa(2, i, k, k))
        first = apply(at(rule, add(i, k), x), L(associate, guard),
                    rw(associate, lambda t: R0.rank(t, x), seen))
        claim = Bex(g, x, AND(EQ(mul(mul(P, P), g), x), R0.rank(i, g)))

        def left0(lu, info):
            one, prior = split(info)
            middle = le_lt(D.in_sum(add(i, k), k), L(associate, guard))
            second = apply(at(rule, i, u), middle, prior)

            def right0(lv, more):
                two, start = split(more)
                eq = combine(pa(11, P, P, v), lift(two, lambda s: mul(P, s)), one)
                return give(claim, v, lt_trans(lv, lu), pair(eq, start))
            return get(second, v, right0)
        rule = gens([i, x], intros([guard.f, seen.f], get(first, u, left0)))
        P, k = mul(P, P), twice(k)
    h, end = R0.h, R0.U

    def fit(lower):
        def subcase(a, e):
            eq = combine(pa(3, a, k), e)
            at_rank = rw(flip(eq), lambda t: R0.rank(t, end), hyp(R0.rank(h, end)))
            result = apply(at(rule, a, end), L(flip(eq), R0.smaller), at_rank)

            def found(lv, pair0):
                factor, rank0 = split(pair0)
                pos = proj(proj(rank0, 0), 0)
                return right(trans(pa(12, v, P), factor), D.factor(pos, P))
            return get(result, v, found)
        return S.gap_le(k, h, V(1812), lower, subcase)
    return fit


def lift_power(le, k):
    # The squaring comparison uses no positivity assumptions.
    for _ in range(k):
        a, b = D.data(le)
        le = le_le(
            right(pa(12, b, a), PN.scale(b, le)), PN.scale(a, le))
    return le


def solve():
    h, b, end, m = R0.h, R0.B, R0.U, R0.m
    n, A = vv(1814, 2)
    q = suc(n)
    ph = hyp(LT(W.Z, h))
    pq = hyp(LT(W.O, q))
    upper = hyp(LE(q, power(h, 11)))
    high = hyp(LT(request(A), end))
    p = lt_trans(pa(6), pq)
    advance = descent()
    k = threshold()
    small = le_le(right(pa(3, power(k, depth), mul(A, A)), D.in_sum(power(k, depth), mul(A, A))), weak_lt(high))
    base = weak_lt(lt_trans(R0.smaller, H(flip(R0.base), at(D.gt, m))))

    def short(l):
        return le_le(lift_power(l, depth), small)

    def long0(l):
        return le_le(lift_power(base, depth), advance(l))
    hbound = tri(h, k, lambda x: short(weak_lt(x)), lambda e: short(left(flip(e), pa(15, k))),
                lambda x: long0(weak_lt(x)))
    pos = [p]
    rise = []
    for i in range(7):
        a = power(q, i)
        rise.append(D.factor(pos[-1], a))
        pos.append(lt_le(pos[-1], rise[-1]))
    plus = le_le(D.plus_l(q, weak_lt(pq)), left(S.prod2(q), D.times_r(D.discard(W.O, q, pq), p)))
    for j in range(1, 5):
        plus = le_le(plus, rise[j])
    first = weak_lt(at(D.gt, n))
    for j in range(5):
        first = le_le(first, rise[j])
    v = power(q, 6)
    together = le_le(D.times_r(first, at(D.zgt, q)), D.times_l(pos[5], plus))
    price = mul(n, mul(v, suc(q)))
    cost = left(flip(combine(flip(pa(11, n, v, suc(q))), lift(pa(12, n, v), lambda a: mul(a, suc(q))),
                      pa(11, v, n, suc(q)))), D.times_l(pos[6], together))
    both = le_le(lift_power(cost, 1), le_le(lift_power(upper, 8), hbound))
    A2 = le_le(D.in_sum(mul(A, A), power(k, depth)), weak_lt(high))

    def half(l):
        return le_le(PN.scale(price, l), both)

    def other(l):
        return le_le(left(pa(12, A, price), PN.scale(A, l)), A2)
    grow = tri(A, price, lambda l: half(weak_lt(l)), lambda e: half(left(flip(e), pa(15, price))),
             lambda l: other(weak_lt(l)))
    out = left(combine(pa(11, n, mul(v, suc(q)), A), lift(pa(11, v, suc(q), A), lambda z: mul(n, z))), grow)
    hs = [*R0.conditions()[:3], R0.rank(h, end), ph.f, pq.f, upper.f, high.f]
    return gens([h, b, end, m, n, A], intros(hs, out))


if __name__ == '__main__':
    R0.init(sys.argv[1])
    W.finish(solve())
