"""Both context indices of the arithmetic placement range over K^4, K = W^2."""
from site_capacity import *
from span import pos2, sq_strict


def prove():
    h, b = vv(914, 2)
    hi, lo = original_frame()
    H0, rad, u, p, w, ell, t = lo
    q = radix(up(h))
    hs = [oldradix(b, h), *size_conditions(h, b)]
    old, max0, *physical, width, tag = map(hyp, hs)
    low = proj(old, 0)
    size = law(previous('budget_width'), h, b, t, old, max0)
    a = radix(h)
    _, adj, derive = setup_normal()
    k = right(flip(width), size)
    for _ in range(5):
        k = Y.halve_le(k)
    lower = derive(doubled(W.O, 4), a, low)
    for _ in range(11):
        lower = plus_bounds(lower, lower)
    big = le_le(lower, k)
    qt = adj(pa(15, q), q, doubled(a, 2))
    for j in range(2, 16):
        qt = le_le(qt, D.in_sum(doubled(a, j), doubled(a, j)))
    qt = le_le(qt, size)
    room = law(previous('rank_window'), H0, alphabet(t), p, u, *physical[4:7], tag, big)
    pq = lt_le(twice_pos(twice_pos(pa(6))), derive(doubled(W.O, 2), q, pa(5, mul(num(4), h)), pa(5, num(4))))
    pt = lt_le(pq, qt)
    span = mul(t, W.O)
    for _ in range(7):
        span = mul(t, span)
    eighth = right(eq(rep(t, 3), span), growth_le(qt, 3))
    strict = le_lt(eighth, add_pos_left(span, lt_le(lt_le(pq, grow_le(pq, 3)), eighth)))
    strict = lt_le(strict, D.in_sum(twice(span), twice(span)))
    strict = H(flip(eq(rad, twice(twice(span)))), strict)
    px = lt_le(pq, grow_le(pq, 3))
    for j in range(15):
        strict = sq_strict(strict, px, lt_trans(px, strict))
        px = pos2(px)
    out = lt_le(strict, room)
    distinguish(out.f, LT(rep(q, 18), u))
    return gens([h, b, *size_parameters()], intros(hs, out))


if __name__ == '__main__':
    run(prove)
