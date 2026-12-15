"""Both unsigned squares at a vertex. The counted cells are the actual sums of threshold trees."""
from grid_columns import *


def square_frame(K, outer, c, D0):
    cost = mul(cell(c), D0)
    return [*guards(K, outer), LE(c, outer), LE(cost, outer), LE(mul(K, cost), outer)]


def squared_entries(K, outer, c, D0, y):
    def edit(t, v):
        tag, args = locate(t)
        if tag in (46, 47) and len(args) == 2:
            return cell_at(c, D0, tag - 46, *args, y, v)
        if tag in (48, 49) and len(args) == 1:
            return single(c, signed0, tag - 48, *args, y, v)
        return R(t, v)
    return at(expand.copy('squared_sum', edit), *frame(), K, outer, c, mul(cell(c), D0), D0)


def prove():
    K, u, c, D0, outer, y = vs = vv(1060, 6)
    i, j = V(803), V(3402)
    a, b, p, r, d = vv(1046, 5)
    v, w = vv(3404, 2)
    x = V(3403)
    cap = suc(c)
    cost = mul(cell(c), D0)
    cellcap = suc(cost)
    hs = [*square_frame(K, outer, c, D0), *list_rules(K, u, c, signed0), LT(y, u)]
    *fr, full, one, ly = map(hyp, hs)
    rows = split(law(previous('grid_columns'), K, u, c, y, full, one, ly), 4)
    source = squared_entries(K, outer, c, D0, y)

    def feed(z):
        nonlocal source
        distinguish(-W.expr[source.f][1], z.f)
        source = use(source, z)
    for t in [*fr, *split(rows[0], 3)[:2], *split(rows[1], 3)[:2]]:
        feed(t)
    extra = []

    def side0(side):
        def value(t):
            return cell_at(c, D0, side, i, j, y, t)
        li, lj = hyp(LT(i, K)), hyp(LT(j, K))
        pos = [(i, K), (j, K)]
        exists = every(pos, [], Bex(v, cellcap, value(v)))
        single0 = every([*pos, (V(3306), cellcap), (V(3307), cellcap)], [value(V(3306)), value(V(3307))], EQ(V(3306), V(3307)))
        vals = [a, b, p, r]
        cut = [*ran(vals, cap), (d, cellcap)]
        tests = [joined(c, signed0, i, y, a, b), joined(c, signed0, j, y, p, r), value(d)]
        exact = every([*pos, *cut], tests, EQ(d, mul(D0, product(side, *vals))))
        extra.extend([exists, single0, exact])
        have = many(hyp(exists), *slots0(pos))

        def take(lv, g):
            return give(Bex(x, cellcap, value(x)), v, lv, g)
        feed(intro_all(pos, get(have, v, take)))
        eq = many(hyp(single0), *slots0([*pos, *ran([v, w], cellcap)]))
        feed(intro_all([*pos, *ran([v, w], cellcap)], eq))
        a0, b0 = vv(804, 2)
        p0, r0, d0 = vv(3460, 3)
        idx = [(i, K), *ran([a0, b0], cap), (j, K), *ran([p0, r0], cap), (d0, cellcap)]
        pred = [single(c, signed0, 0, i, y, a0), single(c, signed0, 1, i, y, b0),
              single(c, signed0, 0, j, y, p0), single(c, signed0, 1, j, y, r0), value(d0)]
        ordered = [*pos, *ran([a0, b0, p0, r0], cap), (d0, cellcap)]
        f0, f1, s0, s1, test = map(hyp, pred)
        end = apply(many(hyp(exact), *slots0(ordered)), pair(f0, f1), pair(s0, s1), test)
        feed(intro_all(idx, intros(pred, end)))
    for g in range(2):
        side0(g)
    results = split(source, 6)
    return gens([*frame(), *vs], intros([*hs, *extra], pack(*results[:4], *[split(p, 3)[-1] for p in results[-2:]])))


if __name__ == '__main__':
    run(prove)
