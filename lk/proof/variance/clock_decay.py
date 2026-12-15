"""Dyadic induction in z up to Q. At its endpoint the physical clock is z^256."""
from variance_block import *


def initial(cap, M):
    return at_each(cap, W.O, lambda x, y: LE(x, M))


def unit_power(k):
    pr = refl(W.O)
    for _ in range(k):
        pr = trans(lift(pr, lambda a: mul(a, a)), pa(10, W.O))
    return pr


def prove():
    Q, cap, E, M = vs = vv(1362, 4)
    B = rep(Q, 8)
    x, y, r, s = vv(1350, 4)
    z = V(1366)
    hs = [dy(Q), initial(cap, M), schedule(B, cap, E)]
    dq, start0, run0 = map(hyp, hs)
    block0 = at(previous('variance_block'), B, cap, E, M)

    def prop(z):
        return IF(LE(z, Q), scaled(cap, z, M, E, rep(z, 8)))
    first = split(at(previous('signed_decay'), rate(), W.O, M, E, W.Z, x, y, r, s), 4)[0]
    start = use(first, apply_pair(start0, cap, W.O, x, y))
    base0 = intro_pair(cap, W.O, x, y, start)
    base = intro(LE(W.O, Q), rw(flip(unit_power(8)), lambda t: scaled(cap, W.O, M, E, t), base0))
    prod = Y.products()

    def advance(u, du, prior):
        upper = hyp(LE(twice(u), Q))
        old = use(prior, le_le(D.in_sum(u, u), upper))
        factor = rep(twice(W.O), 8)
        d = rep(u, 8)
        same = combine(lift(flip(Y.prod2(u)), lambda a: rep(a, 8)), grow_product(twice(W.O), u, 8, None))
        room = left(same, growth_le(upper, 8))
        next0 = law(block0, u, run0, d, grow_dy(prod, du, 8), room, old)
        result = rw(flip(same), lambda t: scaled(cap, twice(u), M, E, t), next0)
        return intro(upper.f, result)
    conclusion = law(dyadic(z, prop, base, advance), Q, dq, pa(15, Q))
    return gens(vs, intros(hs, conclusion))


if __name__ == '__main__':
    run(prove)
