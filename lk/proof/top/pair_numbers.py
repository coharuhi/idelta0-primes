"""An injective pair of natural numbers with both projections bounded by the code."""
from top_blocks import *
from actual import prod_bound


def pack2(a, b):
    s = add(a, b)
    return add(mul(s, s), a)


def prove():
    a, b, c, d = vv(239, 4)
    s, t = add(a, b), add(c, d)
    u, v = pack2(a, b), pack2(c, d)
    norm, adj, derive = setup_normal()

    def includes(a, b):
        s = add(a, b)
        below = caseZero(s, lambda e: left(e, pa(5, mul(s, s))), lambda p: D.factor(p, s))
        return le_le(below, D.in_sum(mul(s, s), a))
    bound = includes(a, b)
    first = le_le(D.in_sum(a, b), bound)
    second = le_le(right(pa(3, b, a), D.in_sum(b, a)), bound)

    def smaller(a, b, c, d, lt):
        s, t = add(a, b), add(c, d)
        v = pack2(c, d)
        le = D.discard(s, t, lt)
        sq = prod_bound(le, le)
        room = derive(suc(pack2(a, b)), v, sq, pa(5, a), pa(5, twice(b)), pa(5, c))
        return lt_le(at(D.gt, pack2(a, b)), room)
    h = hyp(EQ(u, v))

    def same(e):
        adjusted = combine(h, lift(flip(e), lambda z: add(mul(z, z), c)))
        left0 = cancel_left(adjusted, a, c)
        right0 = cancel_left(combine(e, lift(flip(left0), lambda z: add(z, d))), b, d)
        return pair(left0, right0)
    goal = AND(EQ(a, c), EQ(b, d))
    uniq = tri(s, t, lambda l: reject(L(h, smaller(a, b, c, d, l)), goal), same,
        lambda l: reject(H(h, smaller(c, d, a, b, l)), goal))
    return gens([a, b], pack(first, second, gens([c, d], intro(h.f, uniq))))


if __name__ == '__main__':
    run(prove)
