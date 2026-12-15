"""The S175 capacity guards at the actual section word lengths."""
from capacity175 import *
from covered_layout import actual_hs, site, dimensions, indexing, numbering, position, floor_size
from center_site import coordinates
from precision import power


def size_parameters():
    hi, lo = original_frame()
    return [*hi, lo[0], lo[2], lo[3], lo[4], lo[5], lo[6]]


def size_conditions(h, b):
    hi, lo = original_frame()
    H, rad, u, p, w, ell, t = lo
    return [maximum(t, ceiling(request_size(h, b))), *rank_frame(*hi), *mixed_frame(hi, lo),
             EQ(doubled(H, 5), t), rank(rad, p, H, u)]


def prove():
    fields, idx, _, _ = coordinates()
    h, b, m, J, Q, Y, j = fields
    n0, m0, H1, x = idx
    n = row(x)
    q, K, D0, A0, N, T = dimensions(h, b, Q)
    M, _, loc = site(h, b, Q, Y, *idx)
    C = floor_size(q)
    F = indexing(K, n0, D0, m0, T, H1)
    hi, lo = original_frame()
    H0, rad, u, p, w, ell, t = lo
    top = loc(n, M)
    hs = [*actual_hs(*fields), top, *numbering(N, A0, F), *size_conditions(h, b)]
    guards = list(map(hyp, hs))
    *given, end, first, total, one, step = guards[:-18]
    max0, *physical, width, tag = guards[-18:]
    old, miss, *data = given[:-1]
    low = proj(old, 0)
    lq, top0, dy0, small = data[-4:]
    dq = data[7]
    pn = proj(dq, 0)
    pres = suc(up(h))
    v = V(964)

    def read(_, data0):
        lt0, e, _, tag0 = split(data0, 4)
        match = cancel_left(combine(pa(3, W.O, v), flip(e), pa(3, pres, W.O)), v, pres)
        return pair(H(match, lt0), rw(match, lambda i: rank(q, i, J, Q), tag0))
    short, rank0 = split(get(top0, v, read))
    zero = proj(law(previous('no_wrap'), b, h, dq, miss), 0)
    r = V(1145)
    zeroQ = intro_all([(r, suc(Q))], inst(zero, r, lt_le(hyp(LT(r, suc(Q))), D.add_r(lq, W.O))))
    size = law(previous('budget_width'), h, b, t, old, max0)
    qt, depth, storage, price0, price1 = split(law(previous('capacity175'), h, J, t, H0, u, p,
              low, short, size, width, *physical[4:7], tag), 5)
    pa0 = lt_le(pn, grow_le(pn, 3))
    val = le_le(D.factor(pn, Y), small)
    small0 = P.scale(C, val)
    pQ = proj(proj(rank0, 0), 0)
    wide = right(pa(12, rep(Q, 16), mul(C, Q)), D.factor(lt_le(pQ, grow_le(pQ, 16)), mul(C, Q)))
    p3 = lt_le(lt_le(pn, grow_le(pn, 1)), D.factor(pn, rep(q, 1)))
    p6 = lt_le(p3, grow_le(p3, 1))
    p12 = lt_le(p6, grow_le(p6, 1))
    bound = le_le(grow_le(pn, 1), right(pa(12, power(q, 12), rep(q, 1)), D.factor(p12, rep(q, 1))))
    qN = le_le(bound, le_le(right(pa(12, Q, C), D.factor(pQ, C)), wide))
    length_prog = expand.copy('trace_width', F)
    count_prog = expand.copy('mask_count', F)
    i = V(965)

    def ready(li, r):
        at_q = pack(dq, li, r)
        order = [pa0, first, total, one, step]
        compare = law(length_prog, *hi, *lo, N, A0, q, i, *physical, *order, qN, at_q, qt)
        cost = law(count_prog, N, A0, q, pres, J, Q, M, n, i, *order, short, refl(q), dq, rank0, zeroQ, small0, wide, end, at_q)
        co = prod_bound(depth, compare)
        real = left(distribute_right(add(num(14), J), add(num(14), J), i), co)
        return le_le(plus_bounds(cost, cost), right(pa(12, H0, ell), real))
    reach = get(law(total, q, under(qN), dq), i, ready)
    pos = le_lt(pa(5, num(0)), small_head(x, 0))
    out = pack(pos, reach, storage, price0, price1)
    return gens([*fields, *idx, *size_parameters()], intros(hs, out))


if __name__ == '__main__':
    run(prove)
