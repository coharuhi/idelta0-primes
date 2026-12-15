"""Feed the walk's scalar witnesses to all four matrices at once. No diagonal identity is assumed."""
from scalar_lists import *
from matrix_trees import matrix_id, matrix_questions


def shape_hs(x, u, c, e, r, D0, f, outer, loc=mask_at, A=entry, T=matrix_id):
    return [*base_rules(x, u, c, e, r, loc, A), LT(W.Z, D0),
        *[conj(*matrix_frame(length(x, g), outer, c, D0)) for g in range(4)],
        *matrix_questions(x, u, c, D0, f, loc, A, T)]


def specialize_grid(g, x, u):
    X = matrix_term(x, u, g)

    def edit(t, v):
        tag, args = locate(t)
        if tag == 238 and len(args) == 3:
            return X(*args, v)
        if tag in (51, 52) and len(args) == 5:
            return matrix_id(g)(tag - 51, *args, v)
        return R(t, v)
    return expand.copy('grid_exact', edit)


def prediction(g, col, v):
    if col >= 2:
        return scalar(g, col, v)
    return square_terms(col, scalar(g, 0, v), scalar(g, 1, v))


def leaf_equation(x, c, D0, outer, y, v, g, col, T=matrix_id, frm=None):
    a = V(1131)
    K = length(x, g)
    cap = suc(mul(K, outer))
    val = matrix_at(K, outer, c, D0, col % 2, col >= 2, y, a, T(g), frm)
    return every([(a, cap)], [val], EQ(a, mul(D0, prediction(g, col, v))))


def prove(lists, scalar0, thresholds):
    setup_arrays()
    x, u, c, e, r, D0, f, outer = vs = vv(1132, 8)
    y, *neighbors = points = vv(2613, 5)
    v = aux_vars()
    pos = ran(points, u)
    sizes0 = moved_sizes(x, c, v)
    hs = shape_hs(*vs)
    guards0 = list(map(hyp, hs))
    base, positive, frames, items = guards0[:8], guards0[8], guards0[9:13], guards0[13:]
    tables = law(thresholds, *vs[:7], *base, *items)
    sources = split(law(lists, *vs[:5], *base), 4)
    frm = [split(fr, 13) for fr in frames]
    up = frm[1]
    short = le_le(right(pa(12, D0, cell(c)), D.factor(positive, cell(c))), up[9])

    def space(le):
        return le_lt(P.scale(rep(frame()[0], 17), le), up[6])
    ranges = [*up[:6], space(up[8]), up[7], space(short), frm[3][7], frm[0][7]]
    inter = law(scalar0, *frame(), x, u, c, *ranges, *sources)
    given = with_values(x, u, c, points, v)
    actual = apply(many(inter, *slots0([*pos, *sizes0])), *map(hyp, given))
    values0 = split(actual, 4)
    a = V(1131)

    def one_list(g):
        K = length(x, g)
        X = matrix_term(x, u, g)
        cap = suc(mul(K, outer))
        proof = at(specialize_grid(g, x, u), *frame(), row(x), u, K, c, D0, f, outer)
        for t in [*frm[g], proj(base[0], 0), positive, *split(sources[g]), *items[2 * g:2 * g + 2]]:
            distinguish(-W.expr[proof.f][1], t.f)
            proof = use(proof, t)
        ly = hyp(LT(y, u))
        data = split(inst(proof, y, ly), 12)
        compare = split(values0[g], 4)

        def each(col):
            node0 = matrix_at(K, outer, c, D0, col % 2, col >= 2, y, a, matrix_id(g))
            ids = [0, 1] if col < 2 else [col]
            terms = vv(1140, len(ids))

            def take(limits, records):
                pairs = list(zip(terms, limits))
                eqs = [law(compare[i], t, l, p) for i, (t, l), p in zip(ids, pairs, records)]
                got = apply(many(data[8 + col], *pairs, (a, hyp(LT(a, cap)))), *records, hyp(node0))
                if col < 2:
                    left = lift(eqs[0], lambda k: square_terms(col, k, terms[1]))
                    right = lift(eqs[1], lambda k: square_terms(col, scalar(g, 0, v), k))
                    exact = trans(left, right)
                else:
                    exact = eqs[0]
                return trans(got, lift(exact, lambda k: mul(D0, k)))
            eq0 = choose_all([(t, data[2 * i]) for t, i in zip(terms, ids)], take)
            result = intro_all([(a, cap)], intro(node0, eq0))
            distinguish(result.f, leaf_equation(x, c, D0, outer, y, v, g, col))
            return result
        result = pack(*map(each, range(4)))
        print('matrix', g, W.total_lines, flush=True)
        return result
    leaves = intro_all([*pos, *sizes0], intros(given, pack(*map(one_list, range(4)))))
    return gens([*frame(), *vs], intros(hs, pair(tables, leaves)))


if __name__ == '__main__':
    certify(prove)
