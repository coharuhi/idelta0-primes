"""Supply the two radix predecessors, short clock and global depth bound from the actual guards."""
from number_masks import *
from sized_gates import rank_hyp, scale, radix, up, limit
from raised import grow_le
from wordplaces import clock_bound


def dimensions(h, b, Q):
    q = radix(up(h))
    K, D0, A0 = rep(q, 16), rep(q, 13), rep(q, 3)
    N = lift_size(Q, floor_size(q))
    return q, K, D0, A0, N, clock_bound(K, b)


def indexing(K, n, D0, m, T, h):
    return lambda k, d: location(K, n, D0, m, T, h, d, k)


def predecessor(X, px, i, func):
    def take(i, e):
        base = combine(flip(e), pa(3, W.O, i))
        return func(i, base, H(flip(base), at(D.gt, i)))
    return Y.gap_le(W.O, X, i, use(pa(7, X), px), take)


def prove(local, global0, places, nowrap):
    h, b, m, J, Q, y = fields0 = vv(2155, 6)
    u = V(1490)
    n, m0, H1, w = vv(2161, 4)
    q, K, D0, A0, N, T = dimensions(h, b, Q)
    hs = rank_hyp(*fields0)
    old, miss, *fields = map(hyp, hs)
    low, dr, _, _ = split(old, 4)
    lq, top, dy0, small = fields[-4:]
    dq = fields[7]
    pn = proj(dq, 0)
    high = setup_normal()[2](num(16), q, P.scale(num(4), low), pa(5, num(48)))
    pred = suc(up(h))

    def read(_, data):
        lt0, e, _, tag = split(data, 4)
        match = cancel_left(combine(pa(3, W.O, u), flip(e), pa(3, pred, W.O)), u, pred)
        return pair(H(match, lt0), rw(match, lambda i: rank(q, i, J, Q), tag))
    short, rank0 = split(get(top, u, read))
    zero = proj(law(nowrap, b, h, dq, miss), 0)
    t = V(1145)
    zeroQ = intro_all([(t, suc(Q))], inst(zero, t, lt_le(hyp(LT(t, suc(Q))), D.add_r(lq, W.O))))
    base0 = [short, refl(q), dq, rank0, zeroQ, high]
    B, U = scale(h, b, m)[1:3]
    v = V(3638)
    ranked = get(fields[3], v, lambda lv, r: give(Bex(v, suc(U), rank(B, m, h, v)), v, lv, r))
    known = split(law(places, h, b, m, low, dr, *fields[:3], ranked), 7)
    pD = proj(known[2], 0)
    pK = proj(known[1], 0)

    def jump(a, b, pa0, p):
        two = le_le(setup_normal()[2](twice(W.O), q, high, pa(5, num(14))), p)
        one = le_le(left(Y.prod2(a), D.times_r(two, pa0)), grow_le(lt_le(pa0, D.factor(pa0, a)), b - 1))
        return lt_le(add_pos_left(a, pa0), one)
    large = jump(D0, 3, pD, grow_le(pn, 13))
    pa0 = lt_le(pn, grow_le(pn, 3))
    le = le_le(setup_normal()[2](twice(W.O), q, high, pa(5, num(14))), grow_le(pn, 3))
    upper = le_le(left(Y.prod2(A0), D.times_r(le, pa0)), grow_le(lt_le(pa0, D.factor(pa0, A0)), 9))
    gap = lt_le(D.add_l(A0, lt_le(at(D.gt, W.O), le)), upper)
    cap = conj(*numbering(N, A0, indexing(K, n, D0, m0, T, H1)))
    goal = nested([(n, K), (m0, D0), (H1, D0)], cap)

    def solve(n, bn, ln, m0, bm, lm):
        room = last_le(H(bn, large))
        lm0 = last_le(H(bm, gap))
        space = lt_le(at(D.gt, A0), lm0)
        pm = lt_trans(pa0, space)
        params = [bn, room, *known]
        height = split(law(local, K, n, D0, T, *params), 4)[3]

        def finish(lw, idx):
            facts = [*params, pm, bm, lw, idx]
            result = law(global0, q, pred, J, Q, K, n, D0, m0, T, w, *base0, space, *facts)
            return witness(goal, n, ln, m0, lm, w, lw, result)
        return get(height, w, finish)
    final = predecessor(K, pK, n, lambda *ar: predecessor(D0, pD, m0, lambda *bs: solve(*ar, *bs)))
    return gens(fields0, intros(hs, final))


if __name__ == '__main__':
    certify(prove)
