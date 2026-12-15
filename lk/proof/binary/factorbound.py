"""Nonzero factors are short. A nonunit factor strictly lowers the other factor's degree."""
from muldegree import *


def prove():
    mod = Module()
    addlaw = mod.prior('adddegree')
    prod = mod.prior('muldegree')
    x, y, z, a, b = vv(2740, 5)
    Z, O = W.Z, W.O
    px, py = hyp(LT(Z, x)), hyp(LT(Z, y))
    g = hyp(polymul(x, y, z))

    def take(_, hx):
        def other(_, hy):
            dz, lz, uz = split(law(prod, x, y, z, a, b, hx, hy, g), 3)
            da, lx, ux = split(hx, 3)
            db, ly, uy = split(hy, 3)
            pz = lt_le(proj(dz, 0), lz)
            az = le_le(right(pa(12, b, a), D.factor(proj(db, 0), a)), lz)
            bz = le_le(D.factor(proj(da, 0), b), lz)

            def nonunit(t, u, h, dt):
                one = hyp(EQ(O, t))
                small = rw(flip(one), lambda s: LT(u, twice(s)), h)
                equal = D.from_succ(u, O, small)
                bad = hyp(LT(O, u))
                impossible = prove_by_contra(one.f, bad, equal)
                return with_le(use(pa(7, t), proj(dt, 0)), lambda lt: lt, lambda e: absurd(e, impossible, LT(O, t)))
            biga = D.discard(O, a, nonunit(a, x, ux, da))
            bigb = D.discard(O, b, nonunit(b, y, uy, db))
            before_x = left(Y.by2(a), D.times_l(proj(da, 0), bigb))
            before_y = left(Y.prod2(b), D.times_r(biga, proj(db, 0)))
            return pack(pz, lt_le(ux, plus_bounds(az, az)), lt_le(uy, plus_bounds(bz, bz)),
                  intro(LT(O, x), lt_le(uy, le_le(before_y, lz))), intro(LT(O, y), lt_le(ux, le_le(before_x, lz))))
        return get(law(mod.find, y, py), b, other)
    return mod.finish(gens([x, y, z], intros([g.f, px.f, py.f], get(law(mod.find, x, px), a, take))))


if __name__ == '__main__':
    main(prove)
