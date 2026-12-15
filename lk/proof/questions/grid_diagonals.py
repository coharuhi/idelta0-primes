"""Summing the diagonal leaf cells gives D times the diagonal of the signed list."""
from grid_squares import *
import mixed_sum as MS


def set_columns(K, outer):
    PT.q, PT.c, PT.room = K, outer, mul(K, outer)
    MS.q, MS.c, MS.j, MS.x, MS.v, MS.w = K, outer, *vv(3402, 4)
    MS.Z, MS.O = W.Z, W.O
    MS.fr = guards(K, outer)


def prove():
    K, u, c, D0, outer, y = vs = vv(1060, 6)
    i, j = V(803), V(3402)
    a, b, p, r, d = vv(1046, 5)
    v, w = vv(3404, 2)
    x = V(3403)
    cap = suc(c)
    Q = cell(c)
    cost = mul(Q, D0)
    cellcap = suc(cost)
    hs = [*square_frame(K, outer, c, D0), *list_rules(K, u, c, signed0), LT(y, u), LT(W.Z, D0)]
    *fr, full, one, ly, pos = map(hyp, hs)
    rows = split(law(previous('grid_columns'), K, u, c, y, full, one, ly), 4)
    set_columns(K, outer)
    large = fr[-2]
    roomy = le_le(right(pa(12, D0, Q), D.factor(pos, Q)), large)
    extra = []

    def side0(side):
        def val(i, j, t):
            return cell_at(c, D0, side, i, j, y, t)
        lj = hyp(LT(j, K))
        pos = [(i, K), (j, K)]
        exists = every(pos, [], Bex(v, cellcap, val(i, j, v)))
        single0 = every([*pos, (V(3306), cellcap), (V(3307), cellcap)], [val(i, j, V(3306)), val(i, j, V(3307))], EQ(V(3306), V(3307)))
        vals = [a, b, p, r]
        cut = [*ran(vals, cap), (d, cellcap)]
        tests = [joined(c, signed0, i, y, a, b), joined(c, signed0, j, y, p, r), val(i, j, d)]
        exact = every([*pos, *cut], tests, EQ(d, mul(D0, product(side, *vals))))
        extra.extend([exists, single0, exact])
        below = MS.Column(col_graph(c, signed0, y, 2 + side), Q)
        below.prove(roomy, split(rows[2 + side], 3)[:2])
        above = MS.Column(lambda i, d: AND(LT(d, cellcap), val(i, i, d)), outer)

        def diagonal(proof):
            li = hyp(LT(i, K))
            both = many(hyp(proof), (i, li), (i, li))
            return inst(intro_all([(i, K)], both), j, lj)

        def enter(lv, g):
            return give(Bex(x, suc(outer), above.f(j, x)), v, lt_le(lv, D.add_r(large, W.O)), pair(lv, g))
        ready = intro_all([(j, K)], get(diagonal(exists), v, enter))
        e0, e1 = map(lambda d: hyp(above.f(j, d)), (v, w))
        agree = apply(many(diagonal(single0), (v, proj(e0, 0)), (w, proj(e1, 0))), proj(e0, 1), proj(e1, 1))
        only = intro_all([(j, K), *ran([v, w], suc(outer))], intros([e0.f, e1.f], agree))
        above.prove(None, [ready, only])
        s, t = vv(3460, 2)
        first = hyp(below.f(j, s))
        limit, second = split(hyp(above.f(j, t)))

        def recover(la, lb, g):
            term, point = split(g)
            pair0 = pair(give(single(c, signed0, 0, j, y, a), b, lb, term), give(single(c, signed0, 1, j, y, b), a, la, term))
            args = [(a, la), (b, lb)] * 2
            match = apply(many(diagonal(exact), *args, (t, limit)), pair0, pair0, second)
            return trans(match, lift(flip(point), lambda z: mul(D0, z)))
        proof = wrap_ex(first, [a, b], recover)
        step = intro_all([(j, K), (s, below.small), (t, above.small)], intros([first.f, above.f(j, t)], proof))

        def shape(vals):
            return vals[1], mul(D0, vals[0])
        total = MS.equality([below, above], step, lambda _, vals: shape(vals), shape)
        return pack(*below.output(), total)
    result = pair(side0(0), side0(1))
    return gens([*frame(), *vs], intros([*hs, *extra], result))


if __name__ == '__main__':
    run(prove)
