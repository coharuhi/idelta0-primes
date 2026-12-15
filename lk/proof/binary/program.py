"""Express the finite transducer in the alphabet parameter P used by the walk."""
from transducer import *


def program(K, D0, T, P0, w, s, t, F=letter):
    d = V(3722)
    return Bex(d, suc(D0), conj(dy(d), EQ(wordsize(d), P0), LT(w, P0), evaluate(K, D0, T, d, w, s, t, F)))


def injective(a, b, da, db, e):
    def bigger(a, b, da, db, p, e):
        def step(a, b, pa, pb, p):
            return lt_le(D.mul_l(pa, p), D.times_r(weak_lt(p), pb))
        pa0, pb = proj(da, 0), proj(db, 0)
        lt = step(a, b, pa0, pb, p)
        hi = step(mul(a, a), mul(b, b), lt_le(pa0, D.factor(pa0, a)), lt_le(pb, D.factor(pb, b)), lt)
        return reject(L(e, hi), EQ(a, b))
    return tri(a, b, lambda p: bigger(a, b, da, db, p, e), lambda p: p,
               lambda p: flip(bigger(b, a, db, da, p, flip(e))))


def prove():
    K, D0, T, P0, w, s, x, y, u, v, l = vv(3723, 11)
    O, Z = W.O, W.Z
    B = num(16)
    fs = frame(K, D0, T)
    fields = list(map(hyp, fs))
    dn = fields[2]
    base, step, determ, total = split(law(previous('transducer'), K, D0, T, *fields), 4)

    def f(P0, w, s, x):
        return program(K, D0, T, P0, w, s, x)
    lx, ly, ls = map(hyp, [LT(x, K), LT(y, K), LT(s, K)])
    det = hyp(controls(K)[0])

    def compare(lu, a, lv, b):
        du, e, lo, a0 = split(a, 4)
        dv, g, _, b0 = split(b, 4)
        hit = injective(u, v, du, dv, trans(e, flip(g)))
        other = rw(flip(hit), lambda d: evaluate(K, D0, T, d, w, s, y), b0)
        rule = law(determ, det, u, du, last_le(lu))
        return apply(many(rule, (w, H(flip(e), lo)), (s, ls), (x, lx), (y, ly)), a0, other)
    a, b = hyp(f(P0, w, s, x)), hyp(f(P0, w, s, y))
    unique = gens([P0, w, s, x, y], intros([ls.f, lx.f, ly.f, a.f, b.f], get(a, u, lambda *ar: get(b, v, lambda *bs: compare(*ar, *bs)))))
    lu = under(use(pa(7, D0), proj(dn, 0)))
    init = gen(s, intro(ls.f, give(f(O, Z, s, s), O, lu, pack(Y.dy_one(), one_word(), pa(6), proj(law(base, Z, s, ls), 0)))))
    two = twice(O)
    fit = hyp(LE(two, D0))
    lt = lt_le(max0(O), fit)
    ll = hyp(LT(l, B))

    def translate(e):
        e = rw(eq(ap(B, Z, l), l), lambda z: evaluate(K, D0, T, two, z, s, x), e)
        return give(f(B, l, s, x), two, under(fit), pack(dbl(O, Y.dy_one()), eq(wordsize(two), B), ll, e))
    single = law(step, O, Z, s, l, x, lt, Y.dy_one(), proj(grow_dy(Y.products(), dn, 2), 0), ls, ll, lx)
    start, identity = split(law(base, Z, s, ls))
    source = hyp(letter(l, s, x))
    after = translate(use(proj(single, 0), give(step_test(K, D0, T, O, Z, s, l, x), s, ls, pair(start, source))))

    def read(_, data):
        du, e, _, ev = split(data, 4)
        hit = injective(u, two, du, dbl(O, Y.dy_one()), trans(e, eq(B, wordsize(two))))
        now = rw(hit, lambda i: evaluate(K, D0, T, i, l, s, x), ev)
        q = rw(eq(l, ap(B, Z, l)), lambda r: evaluate(K, D0, T, two, r, s, x), now)

        def take(lv, fields):
            old, edge = split(fields)
            return rw(law(identity, v, lv, old), lambda i: letter(l, i, x), edge)
        return get(use(proj(single, 1), q), v, take)
    direct = equiv(source.f, f(B, l, s, x), after, get(hyp(f(B, l, s, x)), u, read))
    one = intro(fit.f, gens([l, s, x], intros([ll.f, ls.f, lx.f], direct)))
    # Prefix composition only needs room for the enlarged alphabet.
    enough = hyp(LE(mul(B, P0), wordsize(D0)))
    move = hyp(letter(l, x, y))
    dest = f(mul(B, P0), ap(B, w, l), s, y)

    def append0(lu, info):
        du, e, lo, ev = split(info, 4)
        large = hyp(LE(D0, u))
        wide = le_le(left(flip(lift(e, lambda p: mul(B, p))), enough), growth_le(large, 2))
        pp = proj(grow_dy(Y.products(), du, 2), 0)
        bad = L(Y.one_l(wordsize(u)), D.mul_lt(lt_le(max0(O), setup_normal()[2](twice(O), B, pa(5, num(14)))), pp))
        short = prove_by_contra(large.f, bad, wide)
        rule = law(step, u, w, s, l, y, short, du, lt_le(H(flip(e), lo), growth_le(last_le(lu), 2)), ls, ll, ly)
        q = give(step_test(K, D0, T, u, w, s, l, y), x, lx, pair(ev, move))
        updated = use(proj(rule, 0), q)
        width = trans(next_word(u), lift(e, lambda p: mul(B, p)))
        bound = lt_le(D.under(B, ap(B, w, l), positive16(), w, l, ll, refl(ap(B, w, l)))[1], P.scale(B, D.discard(w, P0, lo)))
        return give(dest, twice(u), under(spacing(u, D0, du, dn, short)), pack(dbl(u, du), width, bound, updated))
    append = gens([P0, w, s, x, l, y], intros([enough.f, ls.f, lx.f, ll.f, ly.f, a.f, move.f], get(a, u, append0)))
    return gens([K, D0, T], intros(fs, pack(init, one, append, intro(det.f, unique))))


if __name__ == '__main__':
    main(prove)
