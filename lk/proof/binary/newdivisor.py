"""When multiplying by an irreducible p, every newly gained divisor contains p and its cofactor does not."""
from divtools import *


def prove():
    mod = PrimaryDomain()
    p, g, h, f, k, v = vv(2911, 6)
    hp = hyp(irreducible(p))
    pg = hyp(LT(W.Z, g))
    step = hyp(polymul(p, h, g))
    pp, ph, _, _, drop, _ = mod.product_facts(p, h, g, step, pg)
    lower = use(drop, proj(hp, 0))
    target = hyp(divides(g, h))
    no = prove_by_contra(target.f, lower, mod.below(g, h, ph, target)[1])
    top = pair(mod.reflexive(g), no)
    current = hyp(gained(f, g, h))
    fg, miss = split(current)
    pf, le = mod.below(f, g, pg, fg)

    def unit(eq0):
        return absurd(rw(eq0, lambda x: divides(x, h), mod.unit(h)), miss, LT(W.O, f))
    big = with_le(use(pa(7, f), pf), lambda gt: gt, unit)
    claim = hyp(polymul(f, k, g))
    c = mod.calc()
    e = c.match(M(f, k), g, claim)
    e0 = c.match(M(p, h), g, step)
    pk = hyp(divides(p, k))

    def mult(_, gv):
        d = mod.calc(3200)
        for t in (M(f, k), M(p, h)):
            d.register(t, c.val(t), c.graph(t))
        ev = d.match(M(p, v), k, gv)
        both = combine(d.eq(M(p, M(f, v)), M(f, M(p, v))), d.mul(refl(f), ev), e, flip(e0))
        eq0 = mod.cancel_eq(d, p, M(f, v), h, both, pp)
        return d.finish(divide_on(mod, d, f, v, h, eq0, pf))
    absent = prove_by_contra(pk.f, get(pk, v, mult), miss)
    known = rw(flip(e), lambda y: divides(p, y), mod.factor_of(p, h, g, step, pp))
    main = law(mod.prime, p, f, k, hp, put_multiple(c, p, f, k, known), absent)
    rule = gen(k, intro(claim.f, c.finish(pair(absent, main))))
    result = gen(f, intro(current.f, pack(big, le, rule)))
    return mod.finish(gens([p, g, h], intros([hp.f, pg.f, step.f], pack(ph, lower, top, result))))


if __name__ == '__main__':
    main(prove)
