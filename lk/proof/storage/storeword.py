"""Obtain all the arithmetic data required for cheap overlap words."""
from credit import *
import ranks as Rk


def init(path):
    global Z, O, h, B, U, m, K, a0, a, t, x, space, rad, low, root, assume, top, height, addr, pred, L0, w, pars
    A.init0(path)
    Z, O, h, B, U, m, K = A.Z, A.O, A.h, A.B, A.U, A.m, A.K
    Rk.Z, Rk.O = Z, O
    a0, t = vv(2710, 2)
    a = add(a0, Pad.extra())
    x = twice(t)
    space = ceiling(a)
    rad = Pad.cap(t)
    low = up(rep(O, 10), 3)
    pred, root = V(3), V(332)

    def fits(u):
        b = Pad.cap(u)
        return AND(Y.dy(u), Bex(pred, b, conj(*span.frame(u, b, space, pred))))
    top = W.A(root, IF(fits(root), LE(root, t)))
    pars = [*A.pars, a0, t]
    assume = [*T.frame, fits(t), top, LE(x, h)]
    height, addr, L0, w = vv(2712, 4)


def high(threshold):
    eq = refl(rep(O, 10))
    for ix in [10, 20, 40]:
        t0 = rep(O, ix)
        pr = pa(10, t0)
        cur = O
        for _ in range(ix):
            pr = trans(pa(14, t0, cur, cur), lift(pr, twice))
            cur = twice(cur)
        eq = trans(lift(eq, lambda s: mul(s, s)), pr)
    ge = Y.halve_le(left(eq, threshold))
    pos = pa(6)
    for _ in range(64):
        pos = twice_pos(pos)
    gt = add_pos_left(rep(O, 64), pos)
    for ix in range(65, 79):
        gt = lt_le(gt, D.in_sum(rep(O, ix), rep(O, ix)))
    return lt_le(gt, ge)


def fraction(dt, large):
    # At each halving keep a fresh existential so no halved term is assumed total.
    def go(t0, dy0, gt, k, eq):
        if k == 5:
            le = pa(15, t0)
            for i in range(5):
                le = le_le(le, D.in_sum(rep(t0, i), rep(t0, i)))
            proof = pair(dy0, eq)
            target = Bex(height, suc(t), AND(Y.dy(height), EQ(rep(height, 5), t)))
            return give(target, t0, D.bounded_succ(right(eq, le)), proof)
        v = V(2720 + k)
        c = rep(O, 64 - k)
        bound = pa(15, O)
        for i in range(64 - k):
            bound = le_le(bound, D.in_sum(rep(O, i), rep(O, i)))

        def halve(lv, val):
            lower = D.H(flip(val), gt)
            half_gt = prove_by_contra(LE(v, rep(O, 63 - k)), lower,
                           plus_bounds(hyp(LE(v, rep(O, 63 - k))), hyp(LE(v, rep(O, 63 - k)))))
            dh = use(at(row.half, v), rw(flip(val), Y.dy, dy0))
            return go(v, dh, half_gt, k + 1, trans(lift(val, lambda u: rep(u, k)), eq))
        return get(Y.is_even(dy0, le_lt(bound, gt)), v, halve)
    return go(t, dt, large, 0, refl(t))


def prove():
    *frame, fit, maximum, room = map(hyp, assume)
    threshold = use(at(reuse.copy('padding'), a0, t), maximum)
    bound = high(threshold)
    dt, capacity = split(fit)
    nth = le_le(D.in_sum(t, t), room)
    hB = lt_trans(frame[0], H(flip(frame[1]), at(D.gt, m)))
    nb = le_lt(nth, hB)
    width = apply(at(reuse.copy('bitwidth'), *A.pars, t), *frame, dt, nb, nth, bound)
    least = at(reuse.copy('slice32'), t, rad, space, pred, height)
    ceiling0 = split(at(reuse.copy('credit'), a0), 4)[3]

    def smaller(lq, coarse):
        size, eq0, db, _ = split(coarse, 4)
        br = lt_trans(size, H(flip(eq0), at(D.gt, pred)))

        def selected(lh, summary):
            de, eq = split(summary)
            sub = apply(least, *split(coarse, 4), eq)

            def got(la, price):
                sh, du, present, first, cost = split(price, 5)
                paid = apply(at(ceiling0, addr), proj(du, 0), cost)

                def take(lL, lw, summary):
                    long0, lh0, tr = split(summary, 3)
                    pos = pa(6)
                    for _ in range(6):
                        pos = twice_pos(pos)
                    enough = lt_trans(pos, long0)
                    power = Y.one_l(height)
                    for ix in range(6):
                        z = rep(O, ix)
                        power = trans(distribute_right(z, z, height), lift(power, twice))
                    purchase = left(trans(power, lift(eq, twice)), D.times_r(weak_lt(long0), proj(de, 0)))
                    data = pack(sh, eq0, db, present, du, lh0, lw, nb, tr, enough, weak_lt(br), purchase, paid,
                              eq, first, cost, threshold)
                    return intro_exists(Bex(L0, suc(t), Bex(w, K, data.f)), [(L0, lL), (w, lw)], data)
                chosen = wrap_ex(width, [L0, w], take)
                return give(Bex(addr, suc(space), chosen.f), addr, la, chosen)
            end = get(sub, addr, got)
            return give(Bex(height, suc(t), end.f), height, lh, end)
        exist = get(fraction(dt, bound), height, selected)
        return give(Bex(pred, rad, exist.f), pred, lq, exist)
    result = get(capacity, pred, smaller)
    return gens(pars, intros(assume, result))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())
