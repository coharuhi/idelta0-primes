"""Supply the place table for all letters of one word in the chosen frame."""
from clocksquare import *
from stopping import radix, up, limit
from raised import grow_le
from precision import num


def clock_bound(a, b):
    return rep(mul(a, rep(limit(b), 20)), 14)


def prove():
    h, b, m, d, x, y = vv(3650, 6)
    r = radix(h)
    q = radix(up(h))
    a = rep(q, 16)
    B, U = rep(r, 20), rep(limit(b), 20)
    end = rep(q, 13)
    t = clock_bound(a, b)
    v = V(3638)
    hs = [LE(num(14), h), dy(r), LT(h, m), EQ(B, suc(m)), dy(B), Bex(v, suc(U), rank(B, m, h, v))]
    large, dr, short, e, db, top = map(hyp, hs)
    norm, adj, derive = setup_normal()
    prod = Y.products()
    dq = rw(norm(twice(twice(r)), q), dy, dbl(twice(r), dbl(r, dr)))
    pq = proj(dq, 0)
    big = lt_le(max0(W.O), derive(twice(W.O), q, P.scale(num(4), pa(5, h)), pa(5, num(6))))
    da = grow_dy(prod, dq, 16)
    high = lt_le(big, grow_le(pq, 16))
    # q=4r <= r^2, so q^65536 <= r^131072 <= B.
    four = derive(num(4), r, large, pa(5, num(12)))
    small = adj(P.scale(r, four), q, mul(r, r))
    middle = proj(grow_dy(prod, dr, 17), 0)
    room = le_le(growth_le(small, 16), grow_le(middle, 3))
    table = law(previous('clockbudget'), h, B, m, U, a, short, e, db, high, da, room, top)
    next0 = previous('clocksquare')
    size = r
    value = mul(a, U)
    for _ in range(14):
        table = law(next0, a, size, value, high, da, dr, table)
        size, value = mul(size, size), mul(value, value)
        dr = mult(prod, dr, dr)
    assert table.f == covers(a, size, t)
    unit, choose, one, advance = split(law(previous('clockmin'), a, high, da), 4)
    le = growth_le(small, 13)
    dd = hyp(dy(d))
    ld = hyp(LT(d, suc(end)))
    hit = covered(table, d, dd, le_le(last_le(ld), le))
    total = intro_all([(d, suc(end))], intro(dd.f, law(choose, d, t, hit)))
    dn = grow_dy(prod, dq, 13)
    lt = hyp(LT(d, end))
    edge = spacing(d, end, dd, dn, lt)
    upper = grow_le(proj(dn, 0), 3)
    current = hyp(clock(a, d).at(x))
    out = law(advance, d, x, proj(dd, 0), lt_le(lt, upper), current)

    def step(ly, other):
        exact = law(one, twice(d), mul(a, x), y, out, other)
        return left(flip(exact), last_le(ly))
    fit = get(use(inst(total, twice(d), under(edge)), dbl(d, dd)), y, step)
    grow = gens([d, x], intros([lt.f, dd.f, current.f], pair(fit, out)))
    return gens([h, b, m], intros(hs, pack(high, da, dn, unit, total, one, grow)))


if __name__ == '__main__':
    main(prove)
