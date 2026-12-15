"""Fit the full product-threshold range, including the factor two, into the short length."""
from word_data import *
from stopping import radix, up
from raised import grow_le, growth_le, grow_product
from precision import power
from large_normal import setup_normal


def prove():
    h, s = vv(2570, 2)
    q = radix(up(h))
    J, w = rep(q, 12), rep(q, 15)
    hs = [LE(num(14), h), LE(s, J)]
    low, small = map(hyp, hs)
    two = twice(W.O)
    norm, adj, derive = setup_normal()
    # q <= 5h and 5^3 <= h^2, so q^3 <= h^5.
    factor = derive(q, mul(num(5), h), low, pa(5, num(6)))
    cube = prod_bound(factor, prod_bound(factor, factor))
    step = derive(power(num(5), 3), mul(h, h), prod_bound(low, low), pa(5, num(71)))
    h3 = power(h, 3)
    three = adj(le_le(cube, adj(P.scale(h3, step), D.data(cube)[0], power(h, 5))), power(q, 3), power(h, 5))
    _, adj, _ = setup_normal([q])
    nine = prod_bound(three, prod_bound(three, three))
    base = mul(rep(q, 3), q)
    two_le = derive(two, h, low, pa(5, num(12)))
    bound = adj(prod_bound(two_le, nine), mul(two, base), rep(h, 4))
    # Raise this one small inequality, never expanding a giant polynomial.
    high = growth_le(bound, 13)
    sep = grow_product(two, base, 13, None)
    scale0 = grow_product(rep(q, 3), q, 13, None)
    match = trans(scale0, flip(grow_product(w, J, 1, None)))
    move = lift(match, lambda v: mul(rep(two, 13), v))
    right0 = left(trans(sep, move), high)
    room = prod_bound(grow_le(twice_pos(pa(6)), 13), growth_le(P.scale(w, small), 1))
    value = mul(mul(w, s), mul(w, s))
    target = left(combine(distribute_right(W.O, W.O, value), P.both(Y.one_l(value), Y.one_l(value), add)), room)
    return gens([h, s], intros(hs, le_le(target, right0)))


if __name__ == '__main__':
    run(prove)
