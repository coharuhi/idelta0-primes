"""Both unsigned parts of a squared difference, for different component and product bounds."""
from mixed_sum import *
import mixed_sum as MS
import offdiag_total as OD


def boot(path):
    prepare(path)
    global j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full, cell, comp, unit, I, p, r, t, P0, Q0, T0
    j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full = C.j, C.x, C.v, C.w, C.Z, C.O, C.fr, C.h, C.B, C.U, C.m, C.args, C.room, C.q, C.c, C.small, C.full
    comp, cell, unit, I, p, r, t, P0, Q0, T0 = vv(800, 10)
    OD.h, OD.B, OD.U, OD.m, OD.q, OD.cell, OD.rowcap, OD.Z = h, B, U, m, q, cell, mul(q, cell), Z


def entry(s, i, j, v):
    return OD.elt(s, i, j, v)


def components():
    return [Column(array(tag, []), comp) for tag in [48, 49]]


def cellvalue(side, a, b, x, y):
    if side:
        x, y = y, x
    return mul(unit, add(mul(a, x), mul(b, y)))


def recipe(side, cols):
    f, g = cols
    rc = Column(lambda j, w: entry(side, I, j, w), cell, 3810)
    bs, gs = points([*cols, rc], vv(3460, 3))
    bits = [(I, q), (p, f.small), (r, g.small)]
    inputs = [f.f(I, p), g.f(I, r)]
    a, b, d = vv(3460, 3)
    given = every([*bits, *bs], [*inputs, *gs], EQ(d, cellvalue(side, p, r, a, b)))
    return rc, [Ball(I, q, z) for z in rc.pre], given


def dot(side, a, b, x, y):
    if side:
        a, b = b, a
    return add(mul(mul(unit, a), x), mul(mul(unit, b), y))


def square(side, cols, low, high):
    rc, pre, given = recipe(side, cols)
    li = hyp(LT(I, q))
    rc.prove(low, [inst(hyp(f), I, li) for f in pre])
    f, g = cols
    bits = [(I, q), (p, f.small), (r, g.small)]
    inputs = [f.f(I, p), g.f(I, r)]
    bs, gs = points([*cols, rc], vv(3460, 3))
    a, b, d = vv(3460, 3)
    exact = apply(many(hyp(given), *[(s, hyp(LT(s, v))) for s, v in [*bits, *bs]]), *map(hyp, [*inputs, *gs]))
    weights = lambda p, r: [mul(unit, a) for a in ((r, p) if side else (p, r))]
    linear0 = trans(exact, P.identity_eq(cellvalue(side, p, r, a, b), dot(side, p, r, a, b)))
    proof0 = intro_all(bs, intros(gs, linear0))
    summed = linear([*cols, rc], *weights(p, r), proof0)
    rowid = intro_all(bits, intros(inputs, summed))
    # Rename both bound input and output variables before any row parameter is substituted.
    fresh = [(i, u) for i, u in zip(vv(810, 3), [f.full, g.full, rc.full])]
    active = apply(many(rowid, *[(s, hyp(LT(s, v))) for s, v in bits]), *map(hyp, inputs))
    renamed = intro_all(bits, intros(inputs, intro_all(fresh, many(active, *[(s, hyp(LT(s, v))) for s, v in fresh]))))
    outer = Column(OD.arrays(side, False), c)
    exist, same = rc.output()
    exist, same = [inst(intro_all([(I, q)], p0), j, hyp(LT(j, q))) for p0 in [exist, same]]

    def choose(lx, val):
        l = lt_le(lx, D.add_r(high, O))
        return give(Bex(x, small, outer.f(j, x)), x, l, pair(lx, val))
    available = intro_all([(j, q)], get(exist, x, choose))
    hv, hw = [hyp(outer.f(j, z)) for z in (v, w)]
    eq = apply(many(same, (v, proj(hv, 0)), (w, proj(hw, 0))), proj(hv, 1), proj(hw, 1))
    unique = intro_all([(j, q), (v, small), (w, small)], intros([hv.f, hw.f], eq))
    outer.prove(None, [available, unique])
    # In the next linear identity the coefficients are the two completed sums.
    bs, gs = points([*cols, outer], [a, b, d])
    params = [(P0, f.full), (Q0, g.full)]
    sums = [f.val(q, P0), g.val(q, Q0)]
    rowentry = hyp(gs[2])
    sample = apply(many(renamed, *[(s, hyp(LT(s, v))) for s, v in bs[:3]]), *map(hyp, gs[:2]))
    total = apply(many(sample, *[(s, hyp(LT(s, v))) for s, v in params], (d, proj(rowentry, 0))), *map(hyp, sums), proj(rowentry, 1))
    target = dot(side, P0, Q0, a, b)
    exact = trans(total, P.identity_eq(dot(side, a, b, P0, Q0), target))
    proof1 = intro_all(bs, intros(gs, exact))
    result = linear([*cols, outer], *weights(P0, Q0), proof1)
    end = [*params, (T0, outer.full)]
    want = sums + [outer.val(q, T0)]
    eq = apply(many(result, *[(s, hyp(LT(s, v))) for s, v in end]), *map(hyp, want))
    fixed = trans(eq, P.identity_eq(dot(side, P0, Q0, P0, Q0), cellvalue(side, P0, Q0, P0, Q0)))
    answer = intro_all(end, intros(want, fixed))
    return [*pre, given], pack(*outer.output(), answer)


def prove():
    rows = components()
    low, small0, high = map(hyp, [LE(comp, c), LE(cell, c), LE(mul(q, cell), c)])
    for col in rows:
        col.prove(low, list(map(hyp, col.pre)))
    records = [i for col in rows for i in col.output()]
    facts = [square(s, rows, small0, high) for s in [0, 1]]
    hs = [*fr, low.f, small0.f, high.f, *[i for col in rows for i in col.pre], *[i for row, _ in facts for i in row]]
    return gens([*args, comp, cell, unit], intros(hs, pack(*records, *[r for _, r in facts])))


if __name__ == '__main__':
    boot(sys.argv[1])
    import emit_lk
    emit_lk.finish(sys.argv[1], prove())
