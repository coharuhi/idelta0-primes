"""Polynomial long division. Cancel the leading term and use bounded strong induction."""
from polydiv import *


def prove():
    mod = Domain()
    f, a, x, b, j, q, r = vv(2754, 7)
    Z = W.Z
    hf = hyp(lead(f, a))
    da = proj(hf, 0)
    div = E0.divide(row.half)
    divisor = E0.divisor()

    def goal(x):
        return divided(f, a, x)

    def step(ih):
        def small(lt):
            c = mod.calc()
            e = combine(c.add(c.law('*0', f), refl(x)), c.law('+c', Z, x), c.law('+0', x))
            return c.finish(intro_exists(goal(x), [(Z, twice_pos(at(D.zgt, x))), (x, lt)], put_qr(c, f, x, Z, x, e)))

        def large(ge):
            px = lt_le(proj(da, 0), ge)

            def top(_, hx):
                db, bx, high = split(hx, 3)
                ab = prove_by_contra(LT(b, a), lt_le(high, spacing(b, a, db, da, hyp(LT(b, a)))), ge)

                def choose(lj, ej):
                    dj = law(divisor, b, a, j, db, ej)
                    c = mod.calc()
                    p = M(f, j)
                    u = X(x, p)
                    hp = rw(ej, lambda t: lead(c.val(p), t), mod.leading_product(c, f, j, a, j, hf, lead_self(j, dj)))
                    drop = apply(mod.sumlaws(c, x, p, b)[2], hx, hp)
                    earlier = ih(c.val(u), lt_le(drop, bx))

                    def extend(lq, lr, g):
                        d = mod.calc(3200)
                        # Use the same witnesses for p and u when applying distributivity.
                        for t in (p, u):
                            d.register(t, c.val(t), c.graph(t))
                        v = X(j, q)
                        old = read_qr(d, f, d.val(u), q, r, g)
                        combined = X(M(f, v), r)
                        e = combine(d.eq(combined, X(p, X(M(f, q), r))), d.add(d.reflex(p), old), d.eq(X(p, u), x))
                        # q < 2(u+1) <= 2b and j <= b. XOR therefore remains below 2b.
                        jb = lt_le(lj, D.discard(b, twice(b), add_pos_left(b, proj(db, 0))))
                        ub = D.discard(c.val(u), b, drop)
                        qb = lt_le(lq, plus_bounds(ub, ub))
                        bounded = apply(mod.sumlaws(d, j, q, twice(b))[0], dbl(b, db), jb, qb)
                        limit = lt_le(bounded, plus_bounds(weak_lt(under(bx)), weak_lt(under(bx))))
                        result = intro_exists(goal(x), [(d.val(v), limit), (r, lr)], put_qr(d, f, x, v, r, e))
                        return d.finish(result)
                    return c.finish(wrap_ex(earlier, [q, r], extend))
                return get(law(div, a, b, ab, da, db), j, choose)
            return get(law(mod.find, x, px), b, top)
        return by_cases(LT(x, a), small, large)
    result = strong(x, goal, step, V(2761))
    return mod.finish(gens([f, a], intro(hf.f, result)))


if __name__ == '__main__':
    main(prove)
