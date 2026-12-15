"""Read an arbitrary lane at every position, including high zeros, and recover the source of a shifted bit."""
from geometry import *


def prove():
    i, j = vv(1944, 2)
    x, z, N, a, c, r = vv(1946, 6)
    O, Z = W.O, W.Z
    di = hyp(dy(i))
    prod = Y.products()

    def lane0(odd):
        tr = hyp(lane(N, z, x, odd))
        lx, lz = map(hyp, [LT(x, N), LT(z, N)])

        def high(ge):
            dd = side_dy(prod, i, di, odd)
            lo = le_le(ge, below_coord(i, di, odd))
            return both_false(blank(i, x, di, lt_le(lx, ge)), blank(coord(i, odd), z, dd, lt_le(lz, lo)))
        read = by_cases(LT(i, N), lambda l: law(tr, i, l, di), high)
        return intros([lx.f, lz.f, tr.f], gen(i, intro(di.f, read)))
    full = gens([N, z, x], pair(lane0(False), lane0(True)))

    def single():
        da = hyp(dy(a))
        eq0 = hyp(EQ(i, a))
        val = law(previous('bitappend'), a, Z, da, proj(da, 0))
        one = rw(Y.zero_l(a), lambda t: bit(a, t), split(val, 4)[1])
        yes = rw(flip(eq0), lambda t: bit(t, a), one)
        here = hyp(bit(i, a))
        le = positive_digit(i, a, di, here)

        def small(lt):
            agree = law(split(val, 4)[3], i, lt, di)
            found = use(proj(agree, 1), rw(flip(Y.zero_l(a)), lambda t: bit(i, t), here))
            return absurd(found, blank(i, Z, di, proj(di, 0)), eq0.f)
        only = with_le(le, small, lambda e: e)
        return gens([a, i], intros([da.f, di.f], equiv(here.f, eq0.f, only, yes)))

    def shift(n):
        def read(i, di, x, h):
            def descend(v, dv, m, p):
                if not m:
                    le = pa(15, v)
                    for _ in range(n):
                        big, _ = D.data(le)
                        le = le_le(le, D.in_sum(big, big))
                    return give(shifted_bit(moved(v, n), x, n), v, under(le), pack(dv, refl(moved(v, n)), p))
                part = moved(x, m - 1)

                def simple(e):
                    one = rw(flip(e), lambda y: bit(y, twice(part)), p)
                    return absurd(one, lowbit(part, False), shifted_bit(moved(v, n - m), x, n))

                def step(e, du):
                    u = D.data(proj(du, 0))[1]
                    b = rw(flip(e), lambda k: bit(k, twice(part)), p)
                    earlier = use(proj(highbit(part, False, u, du), 0), b)
                    out = descend(u, du, m - 1, earlier)
                    return rw(lift(e, lambda k: moved(k, n - m)), lambda k: shifted_bit(k, x, n), out)
                return half_or_one(v, dv, [c, r][m - 1], simple, step)
            return descend(i, di, n, h)

        def supply(_, data):
            dj, e, h = split(data, 3)
            for s in range(n):
                h = use(proj(highbit(moved(x, s), False, moved(j, s), increase(j, dj, s)), 1), h)
            return rw(e, lambda t: bit(t, moved(x, n)), h)
        b = bit(i, moved(x, n))
        s = shifted_bit(i, x, n)
        result = equiv(b, s, read(i, di, x, hyp(b)), get(hyp(s), j, supply))
        return gens([x, i], intro(di.f, result))
    return pack(full, single(), shift(1), shift(2))


if __name__ == '__main__':
    certify(prove)
