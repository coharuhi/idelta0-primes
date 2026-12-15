"""Supply both product matrices by summing threshold trees of height n and unit den."""
from paired_energy import *
import paired_energy as PE
from actual import prod_bound


def init_product(path):
    start1(path)
    global j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full, cell, comp, unit, I, J, n, u, k, y, l, r, a, b, d, e, err, mask, inner, D0, V0, V1, top, Q, left0, right0
    j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full = C.j, C.x, C.v, C.w, C.Z, C.O, C.fr, C.h, C.B, C.U, C.m, C.args, C.room, C.q, C.c, C.small, C.full
    comp, unit = vv(850, 2)
    left0, right0 = vv(856, 2)
    I, J = vv(803, 2)
    n, u, k, y, l, r, a, b, d = vv(3300, 9)
    e = V(3490)
    Q = twice(mul(comp, comp))
    cell = mul(Q, unit)
    top = suc(cell)


def indicator(side, i, j, k, y, t, x):
    return R(sums.address(51 + side, [k, y, i, j, t]), x)


def total(side, i, j, k, y, x):
    t, p = vv(875, 2)
    weight = AND(IF(LT(t, Q), AND(LT(p, suc(unit)), indicator(side, i, j, k, y, t, p))), IF(LE(Q, t), EQ(p, Z)))
    return W.syntax('S', h, B, U, m, Q, Q, x, t, p, weight)


def amount(side, p, r, a, b):
    if side:
        a, b = b, a
    return add(mul(p, a), mul(r, b))


def value(side, i, j, y, t):
    p, r, a, b = vv(860, 4)
    head = conj(parts(i, y, p, r), parts(j, y, a, b), EQ(t, amount(side, p, r, a, b)))
    for v in reversed([p, r, a, b]):
        head = Bex(v, suc(comp), head)
    return head


def source(side, pos):
    def edit(t, v):
        tag, fields = locate(t)
        if tag == 25 and len(fields) == 3:
            return indicator(side, left0, right0, *fields, v)
        if tag == 27 and len(fields) == 1:
            return value(side, left0, right0, *fields, v)
        return PN.edge0(t, v)

    def rename(z):
        return 875 + z - 3406 if z in (3406, 3407) else z
    host = at(expand.copy('thresholds', edit, rename), h, B, U, m, Q, unit, n, u, e)
    guards, host = elims(host, 8)
    pre, ready = elims(use(host, pos), 5)
    bs = [(left0, q), (right0, q)]
    lp = [(s, hyp(LT(s, q))) for s in [left0, right0]]
    needed = every(bs, [], conj(*pre))
    for f in split(many(hyp(needed), *lp), 5):
        ready = cut(f, ready)
    *ps, leaf = split(ready, 5)
    raw = intro_all(bs, pack(*ps))
    matrix = intro_all([(I, q), (J, q)], many(raw, (I, hyp(LT(I, q))), (J, hyp(LT(J, q)))))
    return guards, needed, matrix, intro_all(bs, leaf)


def exact(side, leaf):
    p, r = vv(804, 2)
    a, b, d = vv(3460, 3)
    bs = [(y, u), (I, q), (p, suc(comp)), (r, suc(comp)), (j, q), (a, suc(comp)), (b, suc(comp)), (d, top)]
    ly, li, lp, lr, lj, la, lb, ld = [hyp(LT(i, h)) for i, h in bs]
    preds = [family(0, y, I, p), family(1, y, I, r), family(0, y, j, a), family(1, y, j, b), total(side, I, j, Z, y, d)]
    fp, fr, fa, fb, fd = map(hyp, preds)
    s = amount(side, p, r, a, b)

    def low(t, lt):
        return D.from_succ(t, comp, lt)
    left, right = low(a, la), low(b, lb)
    if side:
        left, right = right, left
    small = plus_bounds(prod_bound(low(p, lp), left), prod_bound(low(r, lr), right))
    ls = le_lt(small, at(D.gt, Q))
    data = intro_exists(value(side, I, j, y, s), [(p, lp), (r, lr), (a, la), (b, lb)], pack(pair(fp, fr), pair(fa, fb), refl(s)))
    row = use(many(leaf, (I, li), (j, lj), (y, ly), (s, ls)), data)
    result = trans(use(inst(row, d, ld), fd), pa(12, s, unit))
    return intro_all(bs, intros(preds, result))


def prove():
    def edit(t, v):
        tag, fields = locate(t)
        if tag in (46, 47) and len(fields) == 4:
            k0, y0, i0, j0 = fields
            return total(tag - 46, i0, j0, k0, y0, v)
        return R(t, v)

    def rename(z):
        return z - 1200 + 880 if 1200 <= z <= 1203 else z
    dy = hyp(Y.dy(u))
    tables = [source(s, proj(dy, 0)) for s in [0, 1]]
    assert tables[0][0] == tables[1][0]
    host = at(expand.copy('paired_energy', edit, rename), *args, n, u, comp, cell, unit, mul(Q, e))
    frame, host = elims(host, 13)
    assert frame[11] == dy.f
    item = apply(host, *[t[2] for t in tables])
    singles, rest = elims(item, 4)
    proved = apply(rest, *[exact(s, t[3]) for s, t in enumerate(tables)])
    parity, finished = elims(proved, 1)
    hs = [*frame, *tables[0][0][-2:], *singles, *[t[1] for t in tables], *parity]
    return gens([*args, n, u, comp, unit, e], intros(hs, finished))


if __name__ == '__main__':
    init_product(sys.argv[1])
    W.finish(prove())
