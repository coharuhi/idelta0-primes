"""One width bound suffices for the context range, the two image lengths and both scales."""
from budget_width import *
from stopping import up


def volume_hs(h, J, t, H, u, p):
    return [LE(num(14), h), LT(J, suc(up(h))), LE(candidate(h), t),
            EQ(doubled(H, 5), t), *rank_frame(H, alphabet(t), u, p)[:3], rank(alphabet(t), p, H, u)]


def large_enough(h, J, t, H, u):
    q = radix(up(h))
    return [LE(q, t), LE(twice(add(num(14), J)), H), LT(rep(q, 15), u),
            LE(rep(q, 7), upper_scale(twice(t))), LE(rep(q, 6), upper_scale(twice(t)))]


def prove():
    h, J, t, R0, u, p = vv(900, 6)
    a = radix(h)
    q = radix(up(h))
    hs = volume_hs(h, J, t, R0, u, p)
    low, short, size, width, *data = map(hyp, hs)
    _, adj, derive = setup_normal()
    k = right(flip(width), size)
    for _ in range(5):
        k = Y.halve_le(k)
    sixteen = derive(doubled(W.O, 4), a, low)
    lower = le_le(sixteen, pa(15, a))
    for _ in range(11):
        lower = plus_bounds(lower, lower)
    big = le_le(lower, k)

    def extend(x, j, n, pr):
        for r in range(j, n):
            pr = le_le(pr, D.in_sum(doubled(x, r), doubled(x, r)))
        return pr
    qt = le_le(extend(a, 2, 16, adj(pa(15, q), q, doubled(a, 2))), size)
    J0 = last_le(short)
    depth = derive(twice(add(num(14), J)), doubled(a, 4), J0, J0, P.scale(num(8), low), pa(5, num(104)))
    height = le_le(extend(a, 4, 11, depth), k)
    room = law(previous('rank_window'), R0, alphabet(t), p, u, *data, big)
    pq = lt_le(twice_pos(twice_pos(pa(6))), derive(doubled(W.O, 2), q, pa(5, mul(num(4), h)), pa(5, num(4))))
    pt = lt_le(pq, qt)
    span = mul(t, W.O)
    b0 = right(flip(pa(10, t)), pa(15, t))
    for _ in range(7):
        b0 = le_le(b0, D.factor(pt, span))
        span = mul(t, span)
    half = le_le(le_le(qt, b0), D.factor(twice_pos(pa(6)), span))
    strict = le_lt(half, add_pos_left(mul(twice(W.O), span), lt_le(pq, half)))
    strict = H(flip(distribute_right(twice(W.O), twice(W.O), span)), strict)
    from span import pos2, sq_strict
    px0 = pq
    for _ in range(15):
        strict = sq_strict(strict, px0, lt_trans(px0, strict))
        px0 = pos2(px0)
    storage = lt_le(strict, room)
    x = twice(t)
    px = twice_pos(pt)
    product = le_le(growth_le(le_le(qt, D.in_sum(t, t)), 7),
        right(pa(12, rep(x, 6), rep(x, 7)), D.factor(lt_le(px, grow_le(px, 6)), rep(x, 7))))
    words = le_le(D.factor(lt_le(pq, grow_le(pq, 6)), rep(q, 6)), product)
    facts = [qt, height, storage, product, words]
    assert [r.f for r in facts] == large_enough(h, J, t, R0, u)
    return gens([h, J, t, R0, u, p], intros(hs, pack(*facts)))


if __name__ == '__main__':
    run(prove)
