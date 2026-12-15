"""Transitivity, positivity and order bounds for polynomial divisibility."""
from divtools import *


def prove():
    mod = DivDomain()
    a, b, z, u, v = vv(2779, 5)
    az = hyp(divides(a, z))
    pz = hyp(LT(W.Z, z))

    def size(_, g):
        c = mod.calc()
        pa0, pu, _, _, _, smaller = mod.product_facts(a, u, z, g, pz)

        def one(e):
            match = combine(flip(c.law('*1', a)), c.mul(refl(a), e), c.match(M(a, u), z, g))
            return same_le(match)
        le = with_le(use(pa(7, u), pu), lambda gt: weak_lt(use(smaller, gt)), one)
        return c.finish(pair(pa0, le))
    order = gens([a, z], intros([pz.f, az.f], get(az, u, size)))
    ab, bz = hyp(divides(a, b)), hyp(divides(b, z))

    def first(_, gu):
        def second(_, gv):
            c = mod.calc()
            e = combine(flip(c.law('*a', a, u, v)), c.mul(c.match(M(a, u), b, gu), refl(v)), c.match(M(b, v), z, gv))
            return c.finish(from_product(mod, c, a, M(u, v), z, e, pz))
        return get(bz, v, second)
    transitive = gens([a, b, z], intros([pz.f, ab.f, bz.f], get(ab, u, first)))
    return mod.finish(pair(order, transitive))


if __name__ == '__main__':
    main(prove)
