"""Restrict a two-pass tree to a new layout, rounding each node once on the way."""
from locations import *


def lift_tree(n, m, u, c, s, e, A, B, G, H, F, tr, src, compat, precision):
    have, single, canonical, unique, flips, *_ = tr
    total, local, det, leaf, root = split(src, 5)
    available, fixed, low, high, compare = precision
    k, y, d, x, p, a, b = vv(2391, 7)
    z, w, v, i, j, l, t, g = vv(774, 8)
    cap = suc(s)
    T = pull(n, m, u, c, s, A, B, G)

    def enc(y, z):
        return encode(n, m, u, A, B, y, z)

    def canon(z, w):
        return encode(n, u, u, B, B, z, w)

    def open_val(h, z, i, fn):
        return wrap_ex(h, [z, i], lambda lz, li, data: fn(lz, li, *split(data, 3)))
    lk, ly, ld, lx = map(hyp, [LT(k, n), LT(y, m), LT(d, m), LT(x, m)])
    lk1 = hyp(LT(k, suc(n)))

    def supply(lz, ez):
        def read(li, gi):
            def write(la, q):
                return witness(Bex(a, cap, T(k, y, a)), a, la, z, lz, i, li, pack(ez, gi, q))
            return get(inst(available, i, li), a, write)
        return get(law(total, k, lk1, z, lz), i, read)
    complete = intro_all([(k, suc(n)), (y, m)], get(at(have, y), z, supply))

    def equals(lz, li, ez, gi, fi, lw, lj, ew, gj, fj):
        zw = law(single, y, z, lz, w, lw, ez, ew)
        ij = law(det, k, z, i, j, gi, rw(flip(zw), lambda q: G(k, q, j), gj))
        return law(fixed, i, a, b, fi, rw(flip(ij), lambda q: floor_at(c, s, q, b), fj))

    def both(k, y, x, a, b, fn):
        one, two = T(k, y, a), T(k, x, b)
        return intros([one, two], open_val(hyp(one), z, i, lambda *r: open_val(hyp(two), w, j, lambda *q: fn(*r, *q))))
    exact = intro_all([(k, suc(n)), (y, m), (a, cap), (b, cap)], both(k, y, y, a, b, equals))
    place, edge0 = map(hyp, [A(k, d), change(m, d, y, x)])

    def children(lz, li, ez, gi, fi, lw, lj, ew, gj, fj, lv, ll, ev, gl, fl):
        zw = law(single, y, z, lz, w, lw, ez, ew)
        left = rw(flip(zw), lambda q: G(k, q, j), gj)

        def right(lt, info):
            slot = proj(info, 1)
            change0 = law(flips, k, lk, d, ld, t, lt, y, ly, x, lx, z, lz, v, lv, place, slot, edge0, ez, ev)
            e0 = pair(refl(z), give(parts(branch(n, u, B, k, z, z, v), 2)[1], t, lt, pair(slot, change0)))
            return law(local, k, lk, z, lz, z, lz, v, lv, i, li, j, lj, l, ll, e0, gi, left, gl)
        raw = get(inst(hyp(layout(u, n, B)[0]), k, lk), t, right)
        return law(compare, i, p, j, a, l, b, fi, fj, fl, raw)
    readings = [T(suc(k), y, p), T(k, y, a), T(k, x, b)]
    step = open_val(hyp(readings[0]), z, i, lambda *p: open_val(hyp(readings[1]), w, j,
         lambda *q: open_val(hyp(readings[2]), v, l, lambda *r: children(*p, *q, *r))))
    step = intro_all([(k, n), (d, m), (y, m), (x, m), (p, cap), (a, cap), (b, cap)], intros([place.f, edge0.f, *readings], step))

    def at_root(lz, li, ez, gi, fi, lw, lj, ew, gj, fj):
        def fixed0(lg, clause):
            ij = trans(law(clause, z, lz, i, gi), flip(law(clause, w, lw, j, gj)))
            return law(fixed, i, a, b, fi, rw(flip(ij), lambda q: floor_at(c, s, q, b), fj))
        return get(root, g, fixed0)
    constant = intro_all([(y, m), (a, cap), (b, cap)], both(n, y, W.Z, a, b, at_root))

    def final(lz, li, ez, gi, fi):
        clean = law(canonical, y, z, lz, ez)
        real = law(compat, y, ly, z, lz, ez)
        selected = accept(n, u, B, F, z)
        yes, no = split(law(leaf, z, lz, i, gi))

        def unwrap(lw, data):
            same = law(unique, z, lz, z, lz, w, lw, clean, proj(data, 0))
            return use(proj(real, 1), rw(flip(same), F, proj(data, 1)))
        up = give(selected, z, lz, pair(clean, use(proj(real, 0), hyp(H(y)))))
        down = prove_by_contra(selected, get(hyp(selected), w, unwrap), hyp(-H(y)))

        def value(mark, check, exact):
            eq = use(check, mark)
            return law(exact, a, rw(eq, lambda q: floor_at(c, s, q, a), fi))
        return pair(intro(H(y), value(up, yes, high)), intro(-H(y), value(down, no, low)))
    bottom = T(W.Z, y, a)
    flag = intro_all([(y, m), (a, cap)], intro(bottom, open_val(hyp(bottom), z, i, final)))
    result = pack(complete, exact, step, constant, flag)
    assert result.f == smalltree(n, m, s, twice(W.O), A, T, H)
    return result


def scale_facts(c, s, e, pos, cost):
    *rest, check = split(law(previous('convert_scale'), c, s, e, pos), 5)
    return [*rest, use(check, cost)]


def prove():
    n, m, u, c, s, e = vv(800, 6)
    A, B, G, H, F = mask_at, other, entry, tagbit, event
    hs = transport_hs(n, m, u)
    tr = split(law(previous('relocate'), n, m, u, *map(hyp, hs)), 8)
    more = [LT(W.Z, c), LE(mul(s, e), c), initial(n, u, c, e, B, G, F), compatible(n, m, u, A, B, H, F)]
    pos, cost, src, compat = map(hyp, more)
    result = lift_tree(n, m, u, c, s, e, A, B, G, H, F, tr, src, compat, scale_facts(c, s, e, pos, cost))
    return gens([n, m, u, c, s, e], intros(hs + more, result))


if __name__ == '__main__':
    run(prove)
