"""One threshold length covers both signs of all nine polynomials at every vertex."""
from snapshots import *
from precision import power
from raised import growth_le
from large_normal import setup_normal


def cut_limit(q, c):
    return cell(mul(power(q, 10), c))


def terms(i, side, g, h=None, d=None):
    if i == 8:
        return square_terms(side, *g)
    signal = mul(num(8), product(side, *g, *h))
    if i < 4:
        signal = add(add(signal, square_terms(1 - side, *h)), mul(num(4), d[1 - side]))
    return add(signal, mul(num(32), square_terms(1 - side, *g)))


def input_pairs(i, values):
    a, b, *v = values
    g = [twice(a), twice(b)]
    if i == 8:
        return g, None, None
    if i < 4:
        j = 2 * (1 - i % 2)
        return g, v[j:j + 2], v[4 + j:6 + j]
    j = 8 + 2 * (i - 4)
    return g, v[j:j + 2], None


def amount(i, side, values):
    return terms(i, side, *input_pairs(i, values))


def prove():
    q, x, c = vs = vv(1406, 3)
    values = vv(1361, 18)
    idx = snapshot_sizes(x, c, values)
    m = rep(q, 3)
    m2 = mul(m, m)
    B = mul(mul(m, c), mul(m, c))
    two = twice(W.O)
    L = cut_limit(q, c)
    hs = [LE(num(12), q), LE(x, m)]
    low, small = map(hyp, hs)
    limits = [last_le(hyp(LT(i, b))) for i, b in idx]
    _, adj, derive = setup_normal([q])
    one = derive(W.O, q, low, pa(5, num(11)))
    pq = lt_le(pa(6), one)
    pm = lt_le(pq, grow_le(pq, 3))
    low2 = growth_le(low, 1)
    two_le = derive(two, power(q, 2), low2, pa(5, num(142)))
    bound = prod_bound(low2, two_le)
    room = plus_bounds(bound, bound)
    width = twice(power(q, 4))
    high = derive(num(336), width, room, pa(5, num(240)))
    g = [plus_bounds(t, t) for t in limits[:2]]
    ample = D.factor(pm, c)
    caps = twice(mul(m, c))

    def widen(pair):
        result = []
        for t in pair:
            end, start = D.data(t)
            mx = le_le(t, ample) if end == c else le_le(t, prod_bound(small, pa(15, c))) if end == mul(x, c) else None
            if mx is not None:
                t = le_le(mx, D.in_sum(mul(m, c), mul(m, c)))
            else:
                t = le_le(t, plus_bounds(ample, ample))
            assert t.f == LE(start, caps)
            result.append(t)
        return result
    gn = widen(g)

    def cross(side, a, b):
        u, v = b[::-1] if side else b
        return plus_bounds(prod_bound(a[0], u), prod_bound(a[1], v))

    def diagonal(t):
        first = le_le(small, grow_le(pm, 1))
        return le_le(t, prod_bound(first, pa(15, cell(c))))

    def fee(i, side):
        sq = cross(1 - side, gn, gn)
        if i == 8:
            pr = cross(side, gn, gn)
            k = 8
        else:
            _, h, d = input_pairs(i, [W.Z, W.Z, *limits[2:]])
            h = widen(h)
            pr = P.scale(num(8), cross(side, gn, h))
            if i < 4:
                pr = plus_bounds(plus_bounds(pr, cross(1 - side, h, h)), P.scale(num(4), diagonal(d[1 - side])))
            pr = plus_bounds(pr, P.scale(num(32), sq))
            k = 336 if i < 4 else 320
        total0 = amount(i, side, values)
        price = mul(num(k), B)
        right0 = derive(num(k), width, high, pa(5, num(336 - k)))
        return le_le(adj(pr, total0, price), adj(P.scale(B, right0), price, L))
    results = [pair(fee(i, 0), fee(i, 1)) for i in range(9)]
    pay = adj(P.scale(mul(power(q, 20), mul(c, c)), derive(num(4), power(q, 4), le_le(low, grow_le(pq, 2)), pa(5, num(8)))),
            mul(L, two), mul(power(q, 24), mul(c, c)))
    return gens(vs, intros(hs, pair(pay, intro_all(idx, pack(*results)))))


if __name__ == '__main__':
    run(prove)
