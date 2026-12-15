"""At a leaf every entry of either product matrix is the exact scaled unsigned product."""
from product_trees import *


def cell_at(c, D0, side, i, j, y, d, T=grid_indicator, frm=None):
    Q = cell(c)
    return scan(Q, D0, lambda t, v: T(side, W.Z, y, i, j, t, v), Q, d, 875, frm)


def matrix_at(K, outer, c, D0, side, diag, y, v, T=grid_indicator, frm=None):
    value = mul(cell(c), D0)

    def row_value(i, t):
        if diag:
            return AND(LT(t, suc(value)), cell_at(c, D0, side, i, i, y, t, T, frm))
        cells = lambda j, z: cell_at(c, D0, side, i, j, y, z, T, frm)
        return AND(LT(t, suc(mul(K, value))), scan(K, value, cells, K, t, 3810, frm))
    return scan(K, outer, row_value, K, v, frm=frm)


def grid_hs(n, u, K, c, D0, f, X=signed0, loc=mask_at, T=grid_indicator):
    return [*guards(cell(c), D0), LT(W.Z, u), *list_rules(K, u, c, X), *grid_source(n, u, K, c, D0, f, X, loc, T)]


def threshold_lemma(c, D0, side, i, j):
    def edit(t, v):
        tag, args = locate(t)
        if tag == 22 and len(args) == 4:
            return branch(W.Z, V(3301), mask_at, *args)
        if tag == 25 and len(args) == 3:
            k, y, l = args
            return grid_indicator(side, k, y, i, j, l, v)
        if tag == 27 and len(args) == 1:
            return product_record(c, signed0, side, i, j, args[0], v)
        return R(t, v)
    return expand.copy('thresholds', edit, lambda x: x - 3406 + 875 if x in (3406, 3407) else x)


def prove():
    n, u, K, c, D0, f = vs = vv(1040, 6)
    i, j, y = V(856), V(857), V(3303)
    v, w = V(3404), V(3405)
    b = suc(c)
    Q = cell(c)
    cap = suc(mul(Q, D0))
    hs = grid_hs(*vs)
    *fr, pos, all0, one, left0, right0 = map(hyp, hs)
    rows = law(previous('product_trees'), *vs, one, left0, right0)
    li, lj, ly = map(hyp, [LT(i, K), LT(j, K), LT(y, u)])

    def side0(side):
        data = many(proj(rows, side), (i, li), (j, lj))
        result = at(threshold_lemma(c, D0, side, i, j), *frame(), Q, D0, n, u, f)
        for t in [*fr, pos, *split(data, 5)]:
            distinguish(-W.expr[result.f][1], t.f)
            result = use(result, t)
        full, _, same, _, leaves = split(result, 5)

        def value(d):
            return cell_at(c, D0, side, i, j, y, d)

        def enter(lv, record):
            return give(Bex(v, cap, value(v)), v, lv, record)
        index = [(y, u), (i, K), (j, K)]
        at_leaf = [(W.Z, at(D.zgt, n)), (y, ly)]
        has = intro_all(index, get(many(full, *at_leaf), v, enter))
        agree = intro_all(index, many(same, *at_leaf))
        a, r, p, s = vals = vv(1046, 4)
        lts = ran(vals, b)
        bounds = [hyp(LT(*xy)) for xy in lts]
        d = V(1050)
        ld = hyp(LT(d, cap))
        first = joined(c, signed0, i, y, a, r)
        second = joined(c, signed0, j, y, p, s)
        total = product(side, *vals)
        goal = product_record(c, signed0, side, i, j, y, total)
        raw = intro_exists(goal, list(zip(vals, bounds)), pack(hyp(first), hyp(second), refl(total)))
        l0, l1, l2, l3 = map(last_le, bounds)
        if side:
            l2, l3 = l3, l2
        price = plus_bounds(prod_bound(l0, l2), prod_bound(l1, l3))
        proof = law(leaves, y, ly, total, under(price), raw, d, ld, hyp(value(d)))
        exact = trans(proof, pa(12, total, D0))
        out = intro_all([*index, *lts, (d, cap)], intros([first, second, value(d)], exact))
        return pack(has, agree, out)
    return gens([*frame(), *vs], intros(hs, pair(side0(0), side0(1))))


if __name__ == '__main__':
    run(prove)
