"""Small remainders for the walk. Equality implies divisibility. XOR and one shift commute with reduction."""
from divtools import *


def rem(f, x, r):
    q = V(3120)
    return Bex(q, upper(x), qr(f, x, q, r))


def reduced(f, a, x):
    r = V(3121)
    return Bex(r, a, rem(f, x, r))


def make_rem(mod, c, f, a, hf, x, r, lr, q, e):
    # e witnesses f*q + r = x. The canonical quotient has the advertised bound.
    x, q, r = map(c.val, (x, q, r))
    v, w = vv(3122, 2)
    seen = put_qr(c, f, x, q, r, e)

    def take(lv, lw, g):
        ev = proj(law(mod.unique, f, a, x, q, r, v, w, hf, lr, lw, seen, g), 0)
        return give(rem(f, x, r), q, L(flip(ev), lv), seen)
    return wrap_ex(law(mod.ex, f, a, hf, x), [v, w], take)


def prove():
    mod = DivDomain()
    f, a, x, y, z, r, s, t, q, h, w = vv(3125, 11)
    hf = hyp(lead(f, a))
    da, af, _ = split(hf, 3)
    pf = lt_le(proj(da, 0), af)
    lr, ls, lt = map(hyp, [LT(r, a), LT(s, a), LT(t, a)])
    rx, ry = hyp(rem(f, x, r)), hyp(rem(f, y, s))

    def take(lq, lr, g):
        return give(reduced(f, a, x), r, lr, give(rem(f, x, r), q, lq, g))
    supply = gen(x, wrap_ex(law(mod.ex, f, a, hf, x), [q, r], take))

    def one(_, gx):
        def second(_, gy):
            return proj(law(mod.unique, f, a, x, q, r, h, s, hf, lr, ls, gx, gy), 1)
        return get(hyp(rem(f, x, s)), h, second)
    single = gens([x, r, s], intros([lr.f, ls.f, rx.f, rem(f, x, s)], get(rx, q, one)))
    xy = hyp(polyadd(x, y, z))

    def first(_, gx):
        def second(_, gy):
            c = mod.calc(3200)
            ex = read_qr(c, f, x, q, r, gx)
            ey = read_qr(c, f, y, h, s, gy)
            v = X(q, h)
            u = X(r, s)
            e = combine(c.eq(X(M(f, v), u), X(X(M(f, q), r), X(M(f, h), s))),
                    c.add(ex, ey), c.match(X(x, y), z, xy))
            small = apply(mod.sumlaws(c, r, s, a)[0], da, lr, ls)
            rs = hyp(polyadd(r, s, t))
            fixed = c.match(u, t, rs)
            proof = make_rem(mod, c, f, a, hf, z, u, small, v, e)
            return c.finish(intro(rs.f, pair(L(fixed, small), rw(fixed, lambda j: rem(f, z, j), proof))))
        return get(ry, h, second)
    plus0 = gens([x, y, z, r, s, t], intros([lr.f, ls.f, rx.f, ry.f, xy.f], get(rx, q, first)))

    def diff(_, gx):
        def second(_, gy):
            c = mod.calc(3200)
            ex = read_qr(c, f, x, q, r, gx)
            ey = read_qr(c, f, y, h, r, gy)
            v = X(q, h)
            e = combine(c.eq(M(f, v), X(X(M(f, q), r), X(M(f, h), r))),
                      c.add(ex, ey), c.match(X(x, y), z, xy))
            return c.finish(divide_on(mod, c, f, v, z, e, pf))
        return get(hyp(rem(f, y, r)), h, second)
    identical = gens([x, y, z, r], intros([rx.f, rem(f, y, r), xy.f], get(rx, q, diff)))
    onward = hyp(rem(f, twice(r), s))

    def initial(_, gx):
        def second(_, gy):
            c = mod.calc(3200)
            ex = read_qr(c, f, x, q, r, gx)
            ey = read_qr(c, f, twice(r), h, s, gy)
            v = X(twice(q), h)
            # f*(2q+h)+s = 2(f*q) + (fh+s) = 2x.
            move = c.add(c.law('d', f, twice(q), h), refl(s))
            regroup = c.law('+a', M(f, twice(q)), M(f, h), s)
            both = c.add(c.law('even', f, q), ey)
            e = combine(move, regroup, both, c.law('linear', M(f, q), r), c.shift(ex))
            return c.finish(make_rem(mod, c, f, a, hf, twice(x), s, ls, v, e))
        return get(onward, h, second)
    shift = gens([x, r, s], intros([rx.f, ls.f, onward.f], get(rx, q, initial)))
    return mod.finish(gens([f, a], intro(hf.f, pack(supply, single, identical, plus0, shift))))


if __name__ == '__main__':
    main(prove)
