"""Append one bit to the multiplier. Match every old contribution and isolate the new diagonal."""
from polybase import *


def prove():
    x, y, t, i, j, k = vv(2650, 6)
    O = W.O
    dt = hyp(dy(t))
    h = twice(t)
    dh = dbl(t, dt)
    top = add_pos_left(t, proj(dt, 0))
    divisor = E0.divisor()
    data = previous('coefficient')

    def half(odd):
        v = make(y, odd)
        new = lambda a: cell(x, v, h, a)
        old = lambda a: cell(x, y, t, a)
        di = hyp(dy(i))
        li = hyp(LE(i, t))

        def down(_, g):
            e, xi, yj = split(g, 3)
            dj = law(divisor, h, i, j, dh, e)

            def unit(ej):
                ne = trans(lift(ej, lambda u: mul(i, u)), e)
                bad = lt_le(H(flip(trans(flip(pa(10, i)), ne)), top), li)
                return reject(bad, old(i))

            def pair0(ej, dk):
                twice_e = combine(flip(pa(14, i, k, k)), lift(ej, lambda u: mul(i, u)), e)
                eq0 = Y.eq_twice(twice_e)
                yk = use(proj(highbit(y, odd, k, dk), 0), rw(flip(ej), lambda a: bit(a, v), yj))
                return give(old(i), k, under(right(eq0, D.factor(proj(di, 0), k))), pack(eq0, xi, yk))
            return half_or_one(j, dj, k, unit, pair0)

        def up(_, g):
            e, xi, yj = split(g, 3)
            dj = law(divisor, t, i, j, dt, e)
            eq0 = trans(pa(14, i, j, j), lift(e, twice))
            newbit = use(proj(highbit(y, odd, j, dj), 1), yj)
            return give(new(i), twice(j), under(right(eq0, D.factor(proj(di, 0), twice(j)))), pack(eq0, xi, newbit))
        point = equiv(new(i), old(i), get(hyp(new(i)), j, down), get(hyp(old(i)), j, up))
        all_ = gen(i, intros([di.f, li.f], point))
        prefix = map_scan(new, old, t, lambda a, da, le: law(all_, a, da, le))
        step = law(repeat(at(data, x, v), 2), h, t, dt)

        def last(_, g):
            e, xi, yj = split(g, 3)
            ej = cancel_product(proj(dh, 0), trans(e, flip(pa(10, h))))
            return pair(xi, rw(ej, lambda a: bit(a, v), yj))
        low = lowbit(y, odd)
        seen = get(hyp(new(h)), j, last)
        if odd:
            end = equiv(new(h), bit(h, x), proj(seen, 0), give(new(h), O, under(use(pa(7, h), proj(dh, 0))), pack(pa(10, h), hyp(bit(h, x)), low)))
            return join(step, xor_lift(prefix, end))
        negative = prove_by_contra(new(h), proj(seen, 1), low)
        prev = parity_at(new, t)
        remove = boole(iff(xor(prev, new(h)), prev), [prev, new(h)], negative)
        return join(step, remove, prefix)
    law0 = pair(half(False), half(True))
    return gens([x, y, t], intro(dt.f, law0))


if __name__ == '__main__':
    main(prove)
