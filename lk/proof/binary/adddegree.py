"""Two short inputs stay short. At the top bit addition preserves or cancels the leading term."""
from polymodule import *
from leading import lead


def prove():
    mod = Module()
    x, y, z, a, b = vv(2720, 5)
    da = hyp(dy(a))
    g = hyp(polyadd(x, y, z))
    read = op(mod.ops, x, y)[0][1]

    def below(a, da, lx, ly):
        # If z reaches a, its top bit would have to be set in x or in y.
        ge = hyp(LE(a, z))
        pz = lt_le(proj(da, 0), ge)

        def witness(_, hz):
            db, lo, hi = split(hz, 3)
            ab = prove_by_contra(LT(b, a), lt_le(hi, spacing(b, a, db, da, hyp(LT(b, a)))), ge)
            clear = both_false(blank(b, x, db, lt_le(lx, ab)), blank(b, y, db, lt_le(ly, ab)))
            yes = mod.laws(z, b, hz)[0]
            return absurd(use(proj(law(read, z, b, g, db), 0), yes), clear, LT(z, a))
        bad = get(law(mod.find, z, pz), b, witness)
        return prove_by_contra(ge.f, bad, ge)
    lx, ly = hyp(LT(x, a)), hyp(LT(y, a))
    small = intros([da.f, lx.f, ly.f], below(a, da, lx, ly))
    hx, hy = hyp(lead(x, a)), hyp(lead(y, a))
    da, _, ux = split(hx, 3)
    hit = mod.laws(x, a, hx)[0]
    obs = law(read, z, a, g, da)
    atoms = [bit(a, z), bit(a, x), bit(a, y)]
    on = boole(bit(a, z), atoms, obs, hit, blank(a, y, da, ly))
    stay = pack(da, positive_digit(a, z, da, on), below(twice(a), dbl(a, da), ux, lt_trans(ly, add_pos_left(a, proj(da, 0)))))
    off = boole(-bit(a, z), atoms, obs, hit, mod.laws(y, a, hy)[0])
    hz = pack(da, hyp(LE(a, z)), below(twice(a), dbl(a, da), ux, split(hy, 3)[2]))
    drop = prove_by_contra(LE(a, z), mod.laws(z, a, hz)[0], off)
    out = pack(small, intros([hx.f, ly.f], stay), intros([hx.f, hy.f], drop))
    return mod.finish(gens([x, y, z, a], intro(g.f, out)))


if __name__ == '__main__':
    main(prove)
