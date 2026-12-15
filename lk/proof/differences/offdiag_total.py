"""Summing off-diagonal comparisons. Preserve the diagonal exactly on both sides."""
from collect import *
from pairednodes import locate
import collect as C, inst as expand


def begin(path):
    setup(path)
    global j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full, fee, cell, rowcap, inner, t
    j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full = C.j, C.x, C.v, C.w, C.Z, C.O, C.fr, C.h, C.B, C.U, C.m, C.args, C.room, C.q, C.c, C.small, C.full
    fee, cell, inner, t = vv(3820, 4)
    rowcap = mul(q, cell)


def elt(side, i, j, v):
    return R(sums.address(46 + side, [i, j]), v)


def matrix(side):
    b = suc(cell)
    return [Ball(j, q, Ball(inner, q, Bex(x, b, elt(side, j, inner, x)))),
            every([(j, q), (inner, q), (v, b), (w, b)], [elt(side, j, inner, v), elt(side, j, inner, w)], EQ(v, w))]


def estimate():
    b = suc(cell)
    return every([(j, q), (inner, q), (v, b), (w, b)], [-EQ(inner, j), elt(0, j, inner, v), elt(1, j, inner, w)], LE(v, add(w, fee)))


def row(side, j, v):
    i0, t0 = vv(3810, 2)
    raw = AND(IF(LT(i0, q), AND(LT(t0, suc(cell)), elt(side, j, i0, t0))), IF(LE(q, i0), EQ(t0, Z)))
    return W.syntax('S', h, B, U, m, q, q, v, i0, t0, raw)


def arrays(side, diag):
    def fn(i, v):
        if diag:
            return AND(LT(v, suc(cell)), elt(side, i, i, v))
        return AND(LT(v, suc(rowcap)), row(side, i, v))
    return fn


def prove():
    low, high, lj = map(hyp, [LE(cell, c), LE(rowcap, c), LT(j, q)])
    base = [*matrix(0), *matrix(1), estimate()]
    hs = list(map(hyp, base))

    def edit(t, v):
        tag, fields = locate(t)
        if tag in (46, 47) and len(fields) == 1:
            return elt(tag - 46, j, fields[0], v)
        return R(t, v)
    rule = at(expand.copy('offdiag_row', edit, lambda x: 3822 if x == 3402 else x), h, B, U, m, q, cell, j, fee)
    height = D.data(hyp(fr[-1]))[0]
    space = le_lt(P.scale(height, low), hyp(fr[6]))
    local = apply(rule, *map(hyp, fr[:6]), space, hyp(fr[7]), lj, *[inst(p, j, lj) for p in hs])
    a0, b0, a1, b1, prices = split(local, 5)

    def facts(side, diag):
        if diag:
            exist = many(hs[2 * side], (j, lj), (j, lj))
            unique = many(hs[2 * side + 1], (j, lj), (j, lj))
            upper = low
        else:
            exist, unique = [(a0, b0), (a1, b1)][side]
            upper = high
        f = arrays(side, diag)

        def witness(lx, data):
            cap = lt_le(lx, D.add_r(upper, O))
            return give(Bex(x, small, f(j, x)), x, cap, pair(lx, data))
        first = intro_all([(j, q)], get(exist, x, witness))
        g, h0 = map(hyp, [f(j, v), f(j, w)])
        one = apply(many(unique, (v, proj(g, 0)), (w, proj(h0, 0))), proj(g, 1), proj(h0, 1))
        second = intro_all([(j, q), (v, small), (w, small)], intros([g.f, h0.f], one))
        return rowfacts(f, first, second)
    indices = [(s, d) for d in [False, True] for s in [0, 1]]
    data = [facts(*i) for i in indices]
    fs = [arrays(*i) for i in indices]
    vals = vv(3460, 4)
    gs = [hyp(f(j, v)) for f, v in zip(fs, vals)]
    using = apply(many(prices, *[(v, proj(p, 0)) for v, p in zip(vals, gs)]), *[proj(p, 1) for p in gs])
    step = intro_all([(j, q), *bounds(vals, small)], intros([g.f for g in gs], using))

    def law(vs, err):
        a, b, d, e = vs
        return [(add(a, e), add(add(b, d), err))]

    def piece(vs):
        return law(vs, mul(q, fee))

    def goal(t, vs):
        return law(vs, mul(t, mul(q, fee)))
    assert pointwise(fs, piece) == step.f
    total = lift_all(fs, data, step, goal, piece)
    out = [pr for row in data for pr in [at(row[2], q), at(row[3], q)]]
    return gens([*args, cell, fee], intros([*fr, low.f, high.f, *base], pack(*out, total)))


if __name__ == '__main__':
    begin(sys.argv[1])
    W.finish(prove())
