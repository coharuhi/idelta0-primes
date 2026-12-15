"""The fixed candidate g=2^16 a has 2g < 4g^8 <= a^64 for every dyadic a>=16."""
from source175 import *
from raised import grow_le, growth_le


def times_two_power(t, n):
    r = W.O
    p = pa(10, t)
    for _ in range(n):
        p = combine(pa(14, t, r, r), lift(p, twice))
        r = twice(r)
    return p


def dy_up(t, dt, n):
    for _ in range(n):
        dt = dbl(t, dt)
        t = twice(t)
    return dt


def prove():
    a, x = vv(874, 2)
    O = W.O
    hs = [LE(num(16), a), dy(a)]
    low, da = map(hyp, hs)
    g = doubled(a, 16)
    B = alphabet(g)
    dg = dy_up(a, da, 16)
    pg = proj(dg, 0)
    pa0 = proj(da, 0)
    pos = Y.dy_one()
    prod = Y.products()
    span = O
    little = right(flip(pa(10, g)), pa(15, g))
    for j in range(8):
        if j:
            little = le_le(little, D.factor(pg, span))
        span = mul(g, span)
        pos = mult(prod, dg, pos)
    four = twice(twice(O))
    double = at(gen(x, eq(twice(twice(x)), mul(four, x))), span)
    db = rw(double, dy, dy_up(span, pos, 2))
    inc = plus_bounds(little, little)
    big = H(double, le_lt(inc, add_pos_left(twice(span), twice_pos(proj(pos, 0)))))
    lower = le_lt(D.plus_l(g, use(pa(7, g), pg)), big)
    # Derive the small constant comparison by two squarings.
    t4 = doubled(O, 4)
    t8 = doubled(O, 8)
    id8 = times_two_power(t4, 4)
    id16 = trans(lift(id8, lambda z: mul(z, z)), times_two_power(t8, 8))
    a2 = rep(a, 1)
    four0 = le_le(setup_normal()[2](four, a, low, pa(5, num(12))), grow_le(pa0, 1))
    first = left(id16, growth_le(left(eq(num(16), t4), low), 2))
    extra = prod_bound(four0, grow_le(pa0, 1))
    reduced = prod_bound(extra, first)
    h = V(876)
    shape = at(gen(h, eq(mul(mul(four, a), h), mul(four, mul(a, h)))), doubled(O, 16))
    upper = left(trans(shape, lift(times_two_power(a, 16), lambda t: mul(four, t))), reduced)
    # Put the factor 4 on one of the eight factors of g.
    small = le_le(D.factor(twice_pos(twice_pos(pa(6))), g), upper)
    pairs = prod_bound(prod_bound(upper, small), growth_le(small, 1))
    bound = prod_bound(pairs, growth_le(small, 2))
    x0 = mul(four, x)
    raw = mul(mul(mul(x0, x), rep(x, 1)), rep(x, 2))
    final = left(at(gen(x, eq(raw, alphabet(x))), g), bound)
    assert final.f == LE(B, rep(a, 6)) and lower.f == LT(suc(g), B)
    return gen(a, intros(hs, pack(dg, db, lower, final)))


if __name__ == '__main__':
    run(prove)
