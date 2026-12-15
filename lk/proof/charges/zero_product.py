"""Supply the change-of-center test with exactly equal component roots, for any external scale."""
from tree_data import *


def prove():
    n, u, c, e, old, new, F = vv(2451, 7)
    hs = [*rules(n, u, c, e, new), LE(old, c), LE(new, c)]
    *src, lo, hi = map(hyp, hs)
    cap, fee = cross_bounds(c, e, F)
    factors = [coefficients(F, old, new, i) for i in range(2)]
    trees = [linear(entry, c, *p) for p in factors]
    host = previous('affine_nodes')
    norm, adj, derive = setup_normal()

    def build(i):
        A, B = factors[i]
        a, b = [(hi, lo), (lo, hi)][i]
        coeff = mul(num(4), F)
        space = adj(P.scale(coeff, plus_bounds(prod_bound(a, pa(15, c)), prod_bound(b, hi))), affine(A, B, c), cap)
        cost = adj(P.scale(coeff, prod_bound(a, pa(15, e))), mul(A, e), fee)
        return law(host, n, u, c, e, new, A, B, cap, fee, *src, space, cost)
    results = [build(i) for i in range(2)]
    y, z, a, b, v, t, l = vv(2458, 7)
    big = suc(cap)
    pos = [(y, u), (z, u), (a, big), (b, big)]
    vals = [trees[0](n, y, a), trees[1](n, z, b)]
    equal = []
    for i, (leaf, arg) in enumerate([(y, a), (z, b)]):
        top = split(results[i], 4)[-1]
        equal.append(use(many(top, (leaf, hyp(LT(leaf, u))), (arg, hyp(LT(arg, big)))), hyp(vals[i])))
    same = combine(equal[0], norm(*[affine(A, B, new) for A, B in factors]), flip(equal[1]))
    roots = intro_all(pos, intros(vals, same))
    # Identify both component values at a leaf with the products in the walk expansion.
    z0 = W.Z
    data = [entry(z0, y, v), trees[0](z0, y, a), trees[1](z0, y, b)]

    def read(ls, fs):
        lv = hyp(LT(v, suc(c)))
        rule = many(src[1], (z0, at(D.zgt, n)), (y, hyp(LT(y, u))))
        values = []
        for i, (j, lj, f) in enumerate(zip([t, l], ls, fs)):
            T, E = split(f)
            same = apply(many(rule, (j, lj), (v, lv)), T, hyp(data[0]))
            values.append(trans(E, lift(same, lambda x: affine(*factors[i], x))))
        left, right = [affine(A, B, v) for A, B in factors]
        goal = cross_term(F, old, new, v, left, right)
        value = norm(*D.data(hyp(goal)))
        value = rw(flip(values[0]), lambda x: cross_term(F, old, new, v, x, right), value)
        return rw(flip(values[1]), lambda x: cross_term(F, old, new, v, a, x), value)
    term = choose_all(list(zip([t, l], map(hyp, data[1:]))), read)
    leaf = intro_all([(y, u), (v, suc(c)), (a, big), (b, big)], intros(data, term))
    return gens([n, u, c, e, old, new, F], intros(hs, pack(*results, roots, leaf)))


if __name__ == '__main__':
    run(prove)
