"""The unsigned positive component starts below 8DC² plus n local fees."""
from decay_data import *
from tree_ceiling import core_rules


def prove():
    walk = Walk(family_vars())
    point = under(low_period(walk))
    a, b, rules, leaf = split(inst(walk.variance, W.O, point), 4)
    available, step = split(rules, 4)[:2]
    all0 = split(inst(walk.averages, W.O, point), 6)
    T = walk.tree(W.O)

    def node(k, y, v):
        return walk.V(W.O, 0, k, y, v)

    def edit(x, v):
        tag, args = locate(x)
        if tag == 292 and len(args) == 2:
            return node(*args, v)
        if tag == 4 and len(args) == 1:
            return walk.loc(*args, v)
        return R(x, v)
    limit = expand.copy('tree_ceiling', edit)
    given, layout, depth = stage_data(walk)
    y, v = V(1376), V(1379)
    a, r = V(1386), V(1387)
    idx = [(y, walk.u), (v, suc(walk.size))]
    ly, lv = [p for val, p in slots0(idx)]
    input0 = hyp(node(W.Z, y, v))

    def take(lr, top, la, base):
        sq = law(leaf, r, lr, top, y, ly, a, la, top, base)
        exact = law(proj(sq, 0), v, lv, input0)
        first = proj(at(previous('tight_energy'), walk.q, walk.n, walk.c, W.Z, W.Z, W.Z, a, r), 0)
        val = apply(first, last_le(la), last_le(lr))
        return left(flip(exact), val)
    leaf0 = law(all0[1], W.Z, at(D.zgt, walk.n), y, ly)
    out = get(all0[0], r, lambda lr, top: get(leaf0, a, lambda la, base: take(lr, top, la, base)))
    ceiling = intro_all(idx, intro(input0.f, out))
    rule = specialize(limit, [walk.n, walk.u, walk.size, mul(walk.L, walk.f), leaf_ceiling(walk.D, walk.c)],
                     [*layout[:2], available, step, ceiling])
    x, y = vv(1350, 2)
    bounds = ran([x, y], suc(walk.size))
    flags = walk.column(W.O, x, y)
    base0 = rw(unit_power(2), lambda p: walk.V(p, 0, walk.n, W.Z, x), hyp(flags[0]))
    result = law(rule, W.Z, proj(layout[0], 0), x, hyp(LT(*bounds[0])), base0)
    distinguish(result.f, LE(x, walk.M))
    return gens(walk.vs, intros(walk.hs(), intro_all(bounds, intros(flags, result))))


if __name__ == '__main__':
    run(prove)
