"""One and only one primary divisor appears after multiplication by an irreducible."""
from divtools import *


def prove():
    mod = PrimaryDomain()
    p, g, h, f, k, w, v, s, r, t = vv(2920, 10)
    hp = hyp(irreducible(p))
    pg = hyp(LT(W.Z, g))
    step = hyp(polymul(p, h, g))
    new = mod.prior('newdivisor')
    ph, _, top, every = split(law(new, p, g, h, hp, pg, step), 4)

    def test(a):
        return gained(a, g, h)
    start = give(Bex(f, suc(g), test(f)), g, max0(g), top)

    def minimum(lf, data):
        gf, before = split(data)
        big, _, cofactor = split(law(every, f, gf), 3)
        pf = nonzero(big)
        u = V(2892)
        large = hyp(LT(W.O, u))
        uf = hyp(divides(u, f))

        def factor(_, gk):
            missing = proj(law(cofactor, k, gk), 0)

            def divide(_, gw):
                _, pw, _, _, drop, _ = mod.product_facts(u, w, f, gw, pf)
                c = mod.calc()
                ew = c.match(M(u, w), f, gw)
                ek = c.match(M(f, k), g, gk)
                eh = c.match(M(p, h), g, step)
                wf = divide_on(mod, c, w, u, f, trans(c.law('*c', w, u), ew), pw)
                wg = mod.via(w, f, g, pg, wf, proj(gf, 0))
                small = inst(before, w, use(drop, large))
                wh = prove_by_contra(-divides(w, h), pair(wg, hyp(-divides(w, h))), small)

                def choose(_, gv):
                    d = mod.calc(3200)
                    for a in [M(u, w), M(f, k), M(p, h)]:
                        d.register(a, c.val(a), c.graph(a))
                    ev = d.match(M(w, v), h, gv)
                    # w*(p*v)=p*h=g=f*k=w*(u*k).
                    e = combine(d.eq(M(w, M(p, v)), M(p, M(w, v))), d.mul(refl(p), ev), eh, flip(ek),
                              d.mul(flip(ew), refl(k)), d.eq(M(M(u, w), k), M(w, M(u, k))))
                    same = mod.cancel_eq(d, w, M(p, v), M(u, k), e, pw)
                    pk = divide_on(mod, d, p, v, M(u, k), same, nonzero(proj(hp, 0)))
                    witness = put_multiple(d, p, u, k, pk)
                    return d.finish(law(mod.prime, p, u, k, hp, witness, missing))
                return c.finish(get(wh, v, choose))
            return get(uf, w, divide)
        value = get(proj(gf, 0), k, factor)
        property0 = intro_all([(u, suc(f))], intros([large.f, uf.f], value))
        return give(primary_gain(p, g, h), f, lf, pair(pack(hp, big, property0), gf))
    exists = get(Least(test).choose(suc(g), start, f), f, minimum)
    # Any primary gain has to belong to p.
    hf, gf = hyp(primary(f, r)), hyp(test(f))

    def identify(_, gk):
        owner0 = proj(law(split(law(every, f, gf), 3)[2], k, gk), 1)
        rp = mod.dominant(f, r, hf, p, proj(hp, 0), owner0)
        return mod.prime_factor(p, r, hp, proj(proj(hf, 0), 0), rp)
    id0 = get(proj(gf, 0), k, identify)
    owner0 = gens([f, r], intros([hf.f, gf.f], id0))

    def must_divide(f, r, s, hf, gf, gs):
        rr = law(owner0, f, r, hf, gf)
        primary0 = rw(rr, lambda a: primary(f, a), hf)

        def quotient(_, gk):
            miss = proj(law(split(law(every, s, gs), 3)[2], k, gk), 0)
            c = mod.calc()
            e = c.match(M(s, k), g, gk)
            seen = rw(flip(e), lambda y: divides(f, y), proj(gf, 0))
            result = law(mod.coprime, f, p, s, k, primary0, put_multiple(c, f, s, k, seen), miss)
            return c.finish(result)
        return get(proj(gs, 0), k, quotient)
    hs, gs = hyp(primary(s, t)), hyp(test(s))
    fs = must_divide(f, r, s, hf, gf, gs)
    sf = must_divide(s, t, f, hs, gs, gf)
    unique = D.anti(mod.below(f, s, nonzero(split(hs, 3)[1]), fs)[1], mod.below(s, f, nonzero(split(hf, 3)[1]), sf)[1])
    same = gens([f, r, s, t], intros([hf.f, gf.f, hs.f, gs.f], unique))
    return mod.finish(gens([p, g, h], intros([hp.f, pg.f, step.f], pack(exists, owner0, same))))


if __name__ == '__main__':
    main(prove)
