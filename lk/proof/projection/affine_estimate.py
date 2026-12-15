"""Discharge all root readings of one section and pay its marginal projection bill."""
from book_access import *


def prior_section(proof, sample, lc):
    initial = law(proof, *sample.fs, *map(hyp, sample.common()), lc)
    tree = hyp(-W.expr[initial.f][1])
    return tree, use(initial, tree)


def sums0(a, pair0):
    return forest_sum(a.w, a.s, field(pair0), a.frame)


def affine_guard(a):
    return [*a.common(), a.drift.f, LT(a.section, a.q)]


def prove(start, affine):
    setup_arrays()
    a = first_sample()
    hs = affine_guard(a)
    tree, origin = prior_section(start, a, hyp(hs[-1]))
    column = law(affine, *a.fs, *map(hyp, a.common()))
    forest = hyp(-W.expr[column.f][1])
    end = use(column, forest)
    z, v, i, p = vv(2495, 4)
    idx = [(z, suc(a.s)), (v, suc(a.B.A))]
    lz, lv = [h for _, h in slots0(idx)]
    first = hyp(parent(a.u, a.section, z))
    last = hyp(sums0(a, False)(a.u, W.Z, v))
    small, near = split(a.drift)
    charge = at(previous('affine_shift'), a.q, a.n, a.w, a.eta, z, i, p, v)

    def join(bounds, records):
        li, lp = bounds
        node, term = records
        start = law(origin, z, lz, i, li, first, node)
        drift = law(near, i, li, p, lp, node, term)
        margin = law(end, v, lv, p, lp, last, term)
        actual = use_arguments(charge, [a.given[8], a.depth, small, start, drift, margin])
        rule = proj(law(previous('rounding_room'), a.q, a.w, z, W.Z, v, W.Z, a.given[8]), 0)
        return pair(actual, use(rule, actual))
    reads = [(i, a.word_tree(False)[0]), (p, a.word_tree(True)[0])]
    result = intro_all(idx, intros([first.f, last.f], choose_all(reads, join)))
    return gens(a.fs, intros([*hs, tree.f, forest.f], result))


if __name__ == '__main__':
    certify(prove)
