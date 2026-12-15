"""Find an irreducible divisor and prove the prime property by the least-multiplier theorem."""
from divtools import *


def prove():
    mod = AnnDomain()
    g, p, d, t, y = vv(2894, 5)
    O = W.O
    high = hyp(LT(O, g))

    def test(u):
        return AND(LT(O, u), divides(u, g))
    start = give(Bex(p, suc(g), test(p)), g, max0(g), pair(high, mod.reflexive(g)))

    def found(lp, data):
        h, missing = split(data)
        u = V(2890)
        lu, nu, up = map(hyp, [LT(u, p), LT(O, u), divides(u, p)])
        hit = mod.via(u, p, g, nonzero(high), up, proj(h, 1))
        clear = prove_by_contra(up.f, pair(nu, hit), inst(missing, u, lu))
        rule = intro_all([(u, p)], intro(nu.f, clear))
        return give(has_prime(g), p, lp, pair(pair(proj(h, 0), rule), proj(h, 1)))
    exists = gen(g, intro(high.f, get(Least(test).choose(suc(g), start, p), p, found)))
    hp = hyp(irreducible(p))
    pp = nonzero(proj(hp, 0))
    missing = hyp(-divides(p, y))
    cond = hyp(multiple(p, t, y))

    def factor(_, g):
        okay, dp, dt = split(g, 3)
        pd, good = split(okay)

        def unit(e):
            c = mod.calc()
            seen = read_multiple(c, p, d, y, good)
            fix = trans(c.mul(flip(e), refl(y)), c.law('1*', y))
            bad = rw(fix, lambda a: divides(p, a), seen)
            return c.finish(absurd(bad, missing, divides(p, t)))

        def big(gt):
            return rw(mod.prime_factor(p, d, hp, gt, dp), lambda a: divides(a, t), dt)
        return with_le(use(pa(7, d), pd), big, unit)
    hit = get(law(mod.least, p, y, t, pp, cond), d, factor)
    prime = gens([p, t, y], intros([hp.f, cond.f, missing.f], hit))
    return mod.finish(pair(exists, prime))


if __name__ == '__main__':
    main(prove)
