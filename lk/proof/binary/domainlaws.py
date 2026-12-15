"""Cancellation and bounded divisibility on arbitrary polynomial codes."""
from divtools import *


def prove():
    mod = Domain()
    a, b, d, z = vv(2771, 4)
    Z = W.Z
    g = hyp(polymul(a, b, z))
    pz = hyp(LT(Z, z))
    pa0 = hyp(LT(Z, a))
    c = mod.calc()
    short = short_multiple(mod, c, a, b, z, g, pz)
    direct = divide_on(mod, c, a, b, z, c.match(M(a, b), z, g), pa0)
    size = gens([a, b, z], intro(g.f, c.finish(pair(intro(pz.f, short), intro(pa0.f, direct)))))
    c = mod.calc()
    gd = hyp(polymul(a, d, z))
    v = X(b, d)
    zero = combine(c.law('d', a, b, d), c.add(c.match(M(a, b), z, g), c.match(M(a, d), z, gd)), c.law('++', z))

    def positive(p):
        return reject(H(zero, mod.factors(c, a, v, pa0, p)[0]), EQ(Z, c.val(v)))
    ev = caseZero(c.val(v), lambda h: h, positive)
    same = combine(c.eq(b, X(v, d)), c.add(flip(ev), refl(d)), c.eq(X(Z, d), d))
    cancel = gens([a, b, d, z], intros([pa0.f, g.f, gd.f], c.finish(same)))
    c = mod.calc()
    blocks = gen(a, c.finish(pair(self_div(c, a), one_div(c, a))))
    return mod.finish(pack(size, cancel, blocks))


if __name__ == '__main__':
    main(prove)
