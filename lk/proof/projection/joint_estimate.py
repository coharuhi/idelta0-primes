"""Pay the joint comparison for two arbitrary, independently chosen section codes."""
from affine_estimate import *
from joint_bound import paired


def marginal_data(a):
    return [a.drift.f, a.terminal0.f, LT(a.section, a.q)]


def common_hs(a, b):
    return [*paired(a, b), b.space.f, *marginal_data(a), *marginal_data(b)]


def prove(start, joint):
    setup_arrays()
    a, b = actuals()
    args = all_arguments()
    hs = common_hs(a, b)
    tree, origin = prior_section(start, a, hyp(LT(a.section, a.q)))
    same, origin1 = prior_section(start, b, hyp(LT(b.section, b.q)))
    distinguish(tree.f, same.f)
    column = law(joint, *args, *map(hyp, paired(a, b)))
    forest = hyp(-W.expr[column.f][1])
    end = use(column, forest)
    z, d, v, i, p, o, r, j, k, l, m, T = vv(2495, 12)
    idx = [*ran([z, d], suc(a.s)), (v, suc(a.B.A))]
    lz, ld, lv = [h for _, h in slots0(idx)]
    first = hyp(parent(a.u, a.section, z))
    second0 = hyp(parent(a.u, b.section, d))
    last = hyp(sums0(a, True)(a.u, W.Z, v))
    small, near = split(a.drift)
    charge = at(previous('joint_shift'), a.q, a.n, a.w, a.eta, z, i, p, d, o, r, v, j, k, l, m)

    def join(bounds, records):
        li, lp, lo, lr, lj, lk, ll, lm = bounds
        node, term, node1, term1, u0, u1, v0, v1 = records
        start = law(origin, z, lz, i, li, first, node)
        drift = law(near, i, li, p, lp, node, term)
        start1 = law(origin1, d, ld, o, lo, second0, node1)
        drift1 = law(proj(b.drift, 1), o, lo, r, lr, node1, term1)
        var0 = law(a.terminal0, j, lj, k, lk, u0, u1)
        var1 = law(b.terminal0, l, ll, m, lm, v0, v1)
        avg = law(end, p, lp, r, lr, term, term1, v, lv, j, lj, k, lk, l, ll, m, lm, last, term, term1, u0, u1, v0, v1)
        actual = use_arguments(charge, [a.given[8], a.depth, small, start, drift, start1, drift1,
                                     last_le(lz), last_le(lr), var0, var1, avg])
        rule = proj(law(previous('rounding_room'), a.q, a.w, z, d, v, T, a.given[8]), 1)
        return pair(actual, gen(T, use(rule, actual)))
    need = [a.word_tree(False)[0], a.word_tree(True)[0], b.word_tree(False)[0], b.word_tree(True)[0],
          *a.total_variance()[:2], *b.total_variance()[:2]]
    reads = list(zip([i, p, o, r, j, k, l, m], need))
    result = intro_all(idx, intros([first.f, second0.f, last.f], choose_all(reads, join)))
    return gens(args, intros([*hs, tree.f, forest.f], result))


if __name__ == '__main__':
    certify(prove)
