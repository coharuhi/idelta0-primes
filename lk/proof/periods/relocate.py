"""Rearrange n bits between two layouts. Flips commute, and a covered source is recoverable."""
from locations import *


def prove():
    n, m, u = vv(756, 3)
    y, z, v, w, k, d, t, i, l = vv(762, 9)
    j = V(2450)
    A, B = mask_at, other
    hs = transport_hs(n, m, u)
    target = transport(n, m, u)
    dm, aa, sa, da, du, ab, sb, db = map(hyp, hs)

    def ax(x, i):
        return read(m, A, x, i)

    def bx(x, i):
        return read(u, B, x, i)

    def enc(x, z):
        return encode(n, m, u, A, B, x, z)

    def dec(z, x):
        return encode(n, u, m, B, A, z, x)

    def canon(x, z):
        return encode(n, u, u, B, B, x, z)

    def fwd(y):
        return supply(n, u, B, lambda i: ax(y, i), du, [ab, sb, db])
    e0, e1, dyB, rB, copy_y, clean, _ = fwd(y)

    def exists(form, p, u, z):
        return get(p, z, lambda l, g: give(Bex(z, u, form(z)), z, l, g))
    have = gen(y, exists(lambda z: enc(y, z), e0, u, z))
    ly, lz, lv, lw, lk, ld, lt, lj, dj = map(hyp, [LT(y, m), LT(z, u), LT(v, m), LT(w, u), LT(k, n),
                                            LT(d, m), LT(t, u), LT(j, u), dy(j)])
    src, dst, chg, p, q = map(hyp, [A(k, d), B(k, t), change(m, d, y, v), enc(y, z), enc(v, w)])

    def uniq(var, a, b, M, form, one):
        return gen(var, intro_all([(a, M), (b, M)], intros([form(a), form(b)],
            law(one, a, hyp(LT(a, M)), b, hyp(LT(b, M)), hyp(form(a)), hyp(form(b))))))
    single = uniq(y, z, w, u, lambda z: enc(y, z), e1)
    canonical = gen(y, intro_all([(z, u)], intro(p.f, law(clean, z, p))))

    def for_v(g):
        return at(gen(y, g), v)

    def backward(verb):
        return supply(n, m, A, lambda i: bx(verb, i), dm, [aa, sa, da])
    b0, b1, dyA, rA, _, _, covered = backward(z)
    # Uniqueness for recanonicalization, even when the argument is not itself canonical.
    one0 = supply(n, u, B, lambda i: bx(v, i), du, [ab, sb, db])[1]
    uni = intro_all([(v, u), (z, u), (w, u)], intros([canon(v, z), canon(v, w)],
            law(one0, z, lz, w, lw, hyp(canon(v, z)), hyp(canon(v, w)))))

    def value(x, a, copy, xy, i, li, d, ld, t, lt, s, b):
        at_a = law(rA, x, i, li, d, ld, s)
        at_b = law(rB, a, i, li, t, lt, b)
        return combine_iff(combine_iff(reflect(at_b), law(copy, a, xy, i, li)), at_a)

    def matched(li, spot):
        def mask(ll, info):
            dl, s = split(info)
            l0 = value(y, z, copy_y, p, i, li, l, ll, j, lj, s, spot)
            l1 = value(v, w, for_v(copy_y), q, i, li, l, ll, j, lj, s, spot)
            f = EQ(l, d)
            g = EQ(j, t)
            e = law(da, i, li, k, lk, d, ld, rw(hyp(f), lambda x: A(i, x), s), src)
            h = law(db, i, li, k, lk, t, lt, rw(hyp(g), lambda x: B(i, x), spot), dst)
            left = law(sb, k, lk, j, lj, t, lt, rw(e, lambda a: B(a, j), spot), dst)
            right = law(sa, k, lk, l, ll, d, ld, rw(h, lambda a: A(a, l), s), src)
            mark = equiv(f, g, left, right)
            toggled = at_bit(chg, l, ll, dl)
            return boole(iff(bit(j, w), xor(bit(j, z), g)), [bit(j, w), bit(j, z), bit(l, v), bit(l, y), f, g],
                         l0, l1, mark, toggled)
        return get(inst(aa, i, li), l, mask)
    used = Bex(i, n, B(i, j))

    def absent(no):
        def blank(word, encoded):
            has = use(proj(at_bit(encoded, j, lj, dj), 0), hyp(bit(j, word)))
            here = get(has, i, lambda li, g: give(used, i, li, proj(g, 0)))
            return prove_by_contra(bit(j, word), here, no)
        eq = EQ(j, t)
        nmark = prove_by_contra(eq, give(used, k, lk, rw(flip(hyp(eq)), lambda a: B(k, a), dst)), no)
        return boole(iff(bit(j, w), xor(bit(j, z), eq)), [bit(j, w), bit(j, z), eq], blank(z, p), blank(w, q), nmark)
    at_j = by_cases(used, lambda yes: get(yes, i, matched), absent)
    converted = intro_all([(j, u)], intro(dj.f, at_j))
    moves = intro_all([(k, n), (d, m), (t, u), (y, m), (v, m), (z, u), (w, u)],
              intros([src.f, dst.f, chg.f, p.f, q.f], converted))
    full = hyp(covers(n, m, A))
    forward = law(covered, full, y)
    l0 = hyp(LT(j, m))

    def mapread():
        to_y = request(n, A, lambda i: ax(y, i), j)
        to_z = request(n, A, lambda i: bx(z, i), j)

        def cast(reverse):
            def found(li, g):
                pr = law(copy_y, z, p, i, li)
                bit0 = use(proj(pr, int(reverse)), proj(g, 1))
                return give(to_z if reverse else to_y, i, li, pair(proj(g, 0), bit0))
            return get(hyp(to_y if reverse else to_z), i, found)
        return equiv(to_y, to_z, cast(True), cast(False))
    inverse = combine_iff(at_bit(forward, j, l0, dj), mapread())
    inv = intro(full.f, intro_all([(y, m), (z, u)], intro(p.f, intro_all([(j, m)], intro(dj.f, inverse)))))
    back = gen(z, exists(lambda y: dec(z, y), b0, m, y))
    exact = uniq(z, y, v, m, lambda y: dec(z, y), b1)
    facts = [have, single, canonical, uni, moves, inv, back, exact]
    assert [g.f for g in facts] == target
    return gens([n, m, u], intros(hs, pack(*facts)))


if __name__ == '__main__':
    run(prove)
