"""Location of the aligned dyadic block containing a given index."""
from halves import *


def prove():
    n, d, x, l, h, p, q, c, r = vv(2348, 9)
    dn, dd = hyp(Y.dy(n)), hyp(Y.dy(d))
    pd = proj(dd, 0)
    small = hyp(LE(d, n))
    lx = hyp(LT(x, n))
    divides = apply(at(E0.divide(row.half), d, n), small, dd, dn)
    low = mul(d, p)

    def size(lr, law):
        def quotient(lp, lc, eq):
            lo, hi = D.under(d, x, pd, p, c, lc, eq)
            pr = prove_by_contra(LE(r, p), lx, le_le(left(law, D.times_l(pd, hyp(LE(r, p)))), lo))
            fits = right(law, left(D.succmul(d, p), D.times_l(pd, D.discard(p, r, pr))))
            top = pair(fits, point(n, d, p, x, low, pd, lo, H(D.succmul(d, p), hi), refl(low)))
            return give(Bex(l, n, location(n, d, x, l)), low, le_lt(lo, lx), top)
        return wrap_ex(at(use(at(D.div, d), pd), x), [p, c], quotient)
    total = gens([d, x], intros([dd.f, small.f, lx.f], get(divides, r, size)))

    def single(a, b):
        aa, bb = hyp(item(n, d, x, a)), hyp(item(n, d, x, b))

        def cell0(a, k, f):
            eq, lo, hi = split(f, 3)
            return eq, left(eq, lo), H(trans(lift(eq, lambda v: add(v, d)), flip(D.succmul(d, k))), hi)

        def first(lp, left0):
            e1, lo1, hi1 = cell0(a, p, left0)

            def second(lq, right0):
                e2, lo2, hi2 = cell0(b, q, right0)
                eq = D.compare(hyp(pd.f), p, q, lo1, hi1, lo2, hi2)
                return combine(e1, lift(eq, lambda t: mul(d, t)), flip(e2))
            return get(bb, q, second)
        return gens([d, x, a, b], intros([pd.f, aa.f, bb.f], get(aa, p, first)))
    unique = single(l, h)
    O, Z = W.O, W.Z
    unit = point(n, O, x, x, x, pa(6), pa(15, x), at(D.gt, x), P.identity_eq(x, mul(O, x)))
    top = point(n, n, Z, x, Z, proj(dn, 0), pa(5, x), H(flip(Y.zero_l(n)), lx), flip(pa(9, n)))
    special = intro_all([(x, n)], pair(unit, top))
    return gen(n, intro(dn.f, pack(total, unique, special)))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(prove())
