"""Fill a sparse layout with prescribed bits. Readback, uniqueness and canonical form."""
from locations import *


def prove():
    n, u = vv(740, 2)
    z, w, i, d, j, r = vv(750, 6)
    t = V(2450)
    loc = mask_at

    def ask(t):
        return request(n, loc, tagbit, t)

    def form(z):
        return written(n, u, loc, tagbit, z)

    def look(z, i):
        return read(u, loc, z, i)
    hs = [dy(u), *layout(u, n, loc)]
    du, each, same, disjoint = map(hyp, hs)
    laws = properties(n, u, loc, tagbit)

    def fill(a, b):
        return ask(a) if b == W.Z else R(a, b)
    total, ext = split(use(at(expand.copy('cube', fill), u), du))
    exists = get(total, z, lambda lz, p: give(laws[0], z, lz, p))
    lz, lw, li, ld, lt = map(hyp, [LT(z, u), LT(w, u), LT(i, n), LT(d, u), LT(t, u)])
    dt, p, q, here = map(hyp, [dy(t), form(z), form(w), loc(i, d)])
    match = combine_iff(at_bit(p, t, lt, dt), reflect(at_bit(q, t, lt, dt)))
    unique = law(ext, z, lz, w, lw, intro_all([(t, u)], intro(dt.f, match)))
    one = intro_all([(z, u), (w, u)], intros([p.f, q.f], unique))

    def which(lr, f):
        return law(same, i, li, r, lr, d, ld, f, here)
    dd = get(inst(each, i, li), r, lambda lr, f: rw(which(lr, proj(f, 1)), dy, proj(f, 0)))

    def slot(f):
        return intro_all([(i, n), (d, u)], intro(here.f, f))

    def read_at(lr, f):
        _, a, b = split(f, 3)
        return rw(which(lr, a), lambda x: bit(x, z), b)
    back = give(look(z, i), d, ld, pack(dd, here, hyp(bit(d, z))))
    value = gen(z, slot(equiv(look(z, i), bit(d, z), get(hyp(look(z, i)), r, read_at), back)))

    def stored(lr, f):
        dr, place = split(f)

        def base(lj, g):
            e = law(disjoint, j, lj, i, li, r, lr, proj(g, 0), place)
            return rw(e, tagbit, proj(g, 1))
        req = equiv(ask(r), tagbit(i), get(hyp(ask(r)), j, base),
                  give(ask(r), i, li, pair(place, hyp(tagbit(i)))))
        return combine_iff(combine_iff(law(value, z, i, li, r, lr, place), at_bit(p, r, lr, dr)), req)
    recorded = gen(z, intro(p.f, intro_all([(i, n)], get(inst(each, i, li), r, stored))))
    new = request(n, loc, lambda i: look(z, i), t)

    def from_slot(li, g):
        return use(proj(law(value, z, i, li, t, lt, proj(g, 0)), 0), proj(g, 1))
    found = get(hyp(new), i, from_slot)

    def restore(fc):
        def read_true(li, g):
            place = proj(g, 0) if fc is None else g
            real = use(proj(law(value, z, i, li, t, lt, place), 1), hyp(bit(t, z)))
            return give(new, i, li, pair(place, real))
        at_pos = law(fc, t, lt, dt) if fc else use(proj(at_bit(p, t, lt, dt), 0), hyp(bit(t, z)))
        match = equiv(bit(t, z), new, get(at_pos, i, read_true), found)
        return intro_all([(t, u)], intro(dt.f, match))
    clean = gen(z, intro(p.f, restore(None)))
    cover = hyp(covers(n, u, loc))
    full = intro(cover.f, gen(z, restore(cover)))
    facts = [exists, one, slot(dd), value, recorded, clean, full]
    assert [g.f for g in facts] == laws
    return gens([n, u], intros(hs, pack(*facts)))


if __name__ == '__main__':
    run(prove)
