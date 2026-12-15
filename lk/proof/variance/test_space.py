"""One threshold length, one context radix, and inclusive endpoints of all nine paths."""
from realize_data import *
from raised import grow_le, growth_le


def path_id(i, s):
    return add(num(8), add(twice(i), num(s)))


def role(i):
    return num(i) if i < 8 else path_id(num((i - 8) // 2), i % 2)


def capacity(h, x):
    q = radix(up(h))
    n = row(x)
    w, s, K = rep(q, 15), rep(q, 6), rep(q, 16)
    c = mul(w, s)
    L = cut_limit(q, c)
    return [LE(L, rep(h, 17)), LE(L, rep(K, 2)), LE(cell(c), L), LT(w, K),
            *[LE(length(x, g), K) for g in range(4)],
            *[LE(suc(path_length(x, i)), K) for i in range(9)],
            *[LT(role(i), K) for i in range(26)]]


def prove():
    h, x = vv(1980, 2)
    q = radix(up(h))
    n = row(x)
    w, s, K = rep(q, 15), rep(q, 6), rep(q, 16)
    c = mul(w, s)
    p = power(q, 10)
    L = cut_limit(q, c)
    two = twice(W.O)
    hs = [LE(num(14), h), LE(num(12), q), LT(n, rep(q, 3))]
    low, small, depth = map(hyp, hs)
    norm, adj, derive = setup_normal([q])

    def constant(i):
        return derive(num(i), q, small, pa(5, num(12 - i)))
    pq = lt_le(pa(6), adj(constant(1), W.O, q))

    def grow(i, j):
        return grow_le(lt_le(pq, grow_le(pq, i)), j - i)
    # q^10 <= q^16, so q^10 q^64 <= q^128.
    a = adj(D.factor(lt_le(pq, grow_le(pq, 1)), rep(q, 3)), rep(q, 3), p)
    b = adj(D.factor(lt_le(pq, grow_le(pq, 1)), p), p, power(q, 12))
    d = adj(D.factor(lt_le(pq, grow_le(pq, 2)), power(q, 12)), power(q, 12), rep(q, 4))
    ps = mul(p, s)
    short = prod_bound(le_le(le_le(b, d), grow(4, 6)), pa(15, s))
    high = law(previous('threshold_height'), h, ps, low, le_le(short, grow(7, 12)))
    swap = combine(flip(pa(11, w, p, s)), lift(pa(12, w, p), lambda z: mul(z, s)), pa(11, p, w, s))
    height = left(lift(swap, cell), high)
    base = left(swap, P.scale(w, le_le(short, grow(7, 15))))
    sq = growth_le(base, 1)
    room = adj(constant(2), two, q)
    large = le_le(room, grow(0, 17))
    last = le_le(plus_bounds(sq, sq), left(combine(distribute_right(W.O, W.O, rep(q, 17)),
          P.both(Y.one_l(rep(q, 17)), Y.one_l(rep(q, 17)), add)), prod_bound(large, pa(15, rep(q, 17)))))
    enlarge = growth_le(D.factor(lt_le(lt_le(pq, grow(0, 3)), a), c), 1)
    cuts = plus_bounds(enlarge, enlarge)
    wide = le_le(room, grow(0, 15))
    pw = lt_le(pq, grow(0, 15))
    paid = left(combine(distribute_right(W.O, W.O, w), P.both(Y.one_l(w), Y.one_l(w), add)), prod_bound(wide, pa(15, w)))
    lt = lt_le(add_pos_left(w, pw), paid)
    short_n = le_le(weak_lt(depth), grow(3, 16))
    short_x = le_le(short_rows(x), weak_lt(depth))
    four = adj(prod_bound(le_le(constant(4), grow(0, 3)), short_x), twice(twice(x)), rep(q, 4))
    one = le_le(short_x, grow(3, 16))
    lengths = [le_le(four, grow(4, 16)), one, one, short_n]

    def path(i):
        t = suc(path_length(x, i))
        if i < 4:
            return le_le(derive(t, n, pa(5, x), pa(5, num(3 - i // 2))), short_n)
        return le_le(derive(t, q, small, pa(5, num(10 if i < 8 else 11))), grow(0, 16))
    big = growth_le(small, 1)

    def kind(i):
        fits = derive(suc(role(i)), rep(q, 1), big, pa(5, num(143 - i)))
        return lt_le(at(D.gt, role(i)), le_le(fits, grow(1, 16)))
    out = [height, last, cuts, lt, *lengths, *map(path, range(9)), *map(kind, range(26))]
    for a0, b0 in zip(out, capacity(h, x)):
        distinguish(a0.f, b0)
    return gens([h, x], intros(hs, pack(*out)))


if __name__ == '__main__':
    run(prove)
