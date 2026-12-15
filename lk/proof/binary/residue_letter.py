"""Pack the two independently transformed coordinates. Indices outside the active band use the monomial modulus."""
from channel import *
from observe import band
from columns import slot


def active(f, m, l, s, t):
    x, y, r, b = vv(3747, 4)
    body = conj(EQ(s, slot(m, x, y)), channel(f, l, x, y, r, False), channel(f, l, y, x, b, True), EQ(t, slot(m, r, b)))
    return Bex(x, m, Bex(y, m, Bex(r, m, Bex(b, m, body))))


def symbol(m, a, l, s, t):
    return branch(LT(s, mul(m, m)), branch(band(m, a), active(a, m, l, s, t), active(m, m, l, s, t)), EQ(t, s))


def prove():
    mod = DivDomain()
    mod.prior('residue')
    change = mod.prior('channel')
    K, m, a, l, s, f, x, y, r, b, j, k, c, d = vv(3751, 14)
    u, v = vv(3735, 2)
    mm = mul(m, m)
    hs = [dy(m), LE(mm, K), LT(s, K)]
    dm, room, ls = map(hyp, hs)
    pm = proj(dm, 0)
    small = hyp(LT(s, mm))

    def solve(f, hf):
        def F(t):
            return active(f, m, l, s, t)

        def laws(i, j, li, odd):
            return split(proj(law(change, f, m, l, i, j, hf, li), odd))

        def unpack0(_, ly, e):
            low = right(flip(e), D.in_sum(mul(m, x), y))
            lx = prove_by_contra(LE(m, x), small, le_le(P.scale(m, hyp(LE(m, x))), low))

            def store(lr, first, lb, last):
                value = slot(m, r, b)
                hi = lt_le(D.add_l(mul(m, r), lb), D.left(D.succmul(m, r), D.times_l(pm, D.discard(r, m, lr))))
                cells = intro_exists(F(value), [(x, lx), (y, ly), (r, lr), (b, lb)], pack(e, first, last, refl(value)))
                return give(Bex(u, K, F(u)), value, lt_le(hi, room), cells)
            left0 = laws(x, y, lx, 0)[0]
            right0 = laws(y, x, ly, 1)[0]
            return get(left0, r, lambda *ar: get(right0, b, lambda *bs: store(*ar, *bs)))
        full = wrap_ex(law(D.div, m, pm, s), [x, y], unpack0)

        def first(lx, ly, lr, lb, data):
            e, lo, hi, seen = split(data, 4)

            def second(lj, lk, lc, ld, other):
                e0, lo0, hi0, seen0 = split(other, 4)
                ey, ex = same(m, s, pm, y, x, ly, e, k, j, lk, e0)
                lo1 = rw(flip(ex), lambda i: channel(f, l, i, y, c, False), rw(flip(ey), lambda i: channel(f, l, j, i, c, False), lo0))
                hi1 = rw(flip(ex), lambda i: channel(f, l, y, i, d, True), rw(flip(ey), lambda i: channel(f, l, i, j, d, True), hi0))
                er = law(laws(x, y, lx, 0)[1], r, lr, c, lc, lo, lo1)
                eb = law(laws(y, x, ly, 1)[1], b, lb, d, ld, hi, hi1)
                return combine(seen, lift(er, lambda i: slot(m, i, b)), lift(eb, lambda i: slot(m, c, i)), flip(seen0))
            return wrap_ex(hyp(F(v)), [j, k, c, d], second)
        out = wrap_ex(hyp(F(u)), [x, y, r, b], first)
        return pair(full, intro_all([(u, K), (v, K)], intros([F(u), F(v)], out)))
    active0 = band(m, a)
    hf = pack(dm, *split(hyp(active0)))
    base = pack(dm, pa(15, m), add_pos_left(m, pm))

    def case0(f):
        return lambda t: active(f, m, l, s, t)
    good = conditional(K, active0, case0(a), case0(m), solve(a, hf), solve(m, base))

    def compute(t):
        return branch(active0, active(a, m, l, s, t), active(m, m, l, s, t))
    out = conditional(K, small.f, compute, lambda t: EQ(t, s), good, fixed(K, s, ls))
    assert out.f == functional(K, lambda t: symbol(m, a, l, s, t))
    return mod.finish(gens([K, m, a, l, s], intros(hs, out)))


if __name__ == '__main__':
    main(prove)
