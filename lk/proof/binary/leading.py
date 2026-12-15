"""The leading monomial as a mask. No logarithm symbol or exponentiation function."""
from polybase import *


def lead(x, a):
    return conj(dy(a), LE(a, x), LT(x, twice(a)))


def leading_exists(x):
    a = V(2680)
    return Bex(a, suc(x), lead(x, a))


def lc(lead0, a, b):
    # Compare one leading monomial to a dyadic threshold.
    da, l, h = split(lead0, 3)
    db = hyp(dy(b))

    def less(p):
        return lt_le(h, spacing(a, b, da, db, p))

    def more(p):
        return le_le(p, l)
    return intro(db.f, pair(intro(LT(a, b), less(hyp(LT(a, b)))), intro(LE(b, a), more(hyp(LE(b, a))))))


def prove():
    x, a, b, n = vv(2682, 4)
    O, Z = W.O, W.Z
    px = hyp(LT(Z, x))

    def choose(ln, lt, dn):
        def half(_, e):
            da = law(row.half, a, rw(flip(e), dy, dn))
            bound = H(flip(e), lt)
            le = prove_by_contra(LT(x, a), ln, right(e, plus_bounds(D.discard(x, a, hyp(LT(x, a))), D.discard(x, a, hyp(LT(x, a))))))
            return give(leading_exists(x), a, under(le), pack(da, le, bound))
        return get(Y.is_even(dn, le_lt(use(pa(7, x), px), lt)), a, half)
    exists = gen(x, intro(px.f, powerabove(x, n, choose)))
    gx = hyp(lead(x, a))
    da, lo, hi = split(gx, 3)
    eq0 = eq(x, add(mul(twice(a), Z), x))
    seen = use(proj(value(a, Z, x, eq0, hi, proj(da, 0)), 1), lo)

    def unique(g, h):
        d, l, r = split(g, 3)
        f, m, s = split(h, 3)
        return prove_by_contra(LT(a, b), le_lt(m, r), spacing(a, b, d, f, hyp(LT(a, b))))
    gy = hyp(lead(x, b))
    db, m, s = split(gy, 3)
    ab = unique(gx, gy)
    ba = prove_by_contra(LT(b, a), le_lt(lo, s), spacing(b, a, db, da, hyp(LT(b, a))))
    shifted = pack(dbl(a, da), plus_bounds(lo, lo), twice_lt(hi))
    return pack(exists, gens([x, a], intro(gx.f, pack(seen, shifted, gen(b, lc(gx, a, b)), gen(b, intro(gy.f, D.anti(ba, ab)))))))


if __name__ == '__main__':
    main(prove)
