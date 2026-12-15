"""Unique quotient and remainder. The bound on a remainder difference rules out a nonzero quotient difference."""
from polydiv import *


def prove():
    mod = Domain()
    f, a, x, q, r, h, s, b = vv(2762, 8)
    Z = W.Z
    hf = hyp(lead(f, a))
    da = proj(hf, 0)
    lr, ls = hyp(LT(r, a)), hyp(LT(s, a))
    g, p = hyp(qr(f, x, q, r)), hyp(qr(f, x, h, s))
    c = mod.calc()
    hit = read_qr(c, f, x, q, r, g)
    hit2 = read_qr(c, f, x, h, s, p)
    v, d = X(q, h), X(r, s)
    lhs = X(M(f, q), r)
    rhs = X(M(f, h), s)
    equality = combine(c.eq(M(f, v), X(X(lhs, rhs), d)), c.add(c.add(hit, hit2), c.reflex(d)),
             c.eq(X(X(x, x), d), d))
    below = apply(mod.sumlaws(c, r, s, a)[0], da, lr, ls)

    def positive(pv):
        def degree(_, hv):
            hz = mod.leading_product(c, f, v, a, b, hf, hv)
            prior = right(pa(12, b, a), D.factor(proj(proj(hv, 0), 0), a))
            bad = le_le(prior, proj(proj(hz, 1), 0))
            return absurd(L(flip(equality), below), bad, EQ(Z, c.val(v)))
        return get(law(mod.find, c.val(v), pv), b, degree)
    zero = caseZero(c.val(v), lambda e: e, positive)
    zero2 = combine(flip(equality), c.mul(refl(f), flip(zero)), c.law('*0', f))

    def diff(a, b, p):
        return combine(c.eq(a, X(X(a, b), b)), c.add(p, refl(b)), c.eq(X(Z, b), b))
    result = c.finish(pair(diff(q, h, flip(zero)), diff(r, s, zero2)))
    return mod.finish(gens([f, a, x, q, r, h, s], intros([hf.f, lr.f, ls.f, g.f, p.f], result)))


if __name__ == '__main__':
    main(prove)
