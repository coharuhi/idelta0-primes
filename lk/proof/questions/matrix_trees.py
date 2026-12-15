"""Supply the eight threshold hypotheses of the one-step walk proof."""
from product_trees import *


def matrix_id(g):
    return lambda side, k, y, i, j, t, v: tagged(116 + 2 * g + side, [k, y, i, j, t], v)


def matrix_questions(x, u, c, D0, f, loc=mask_at, A=entry, T=matrix_id):
    return [pr for g in range(4) for pr in grid_source(row(x), u, length(x, g), c, D0, f, matrix_term(x, u, g, loc, A), loc, T(g))]


def prove(lists):
    setup_arrays()
    x, u, c, e, r, D0, f = vs = vv(1031, 7)
    hs = [*base_rules(x, u, c, e, r), *matrix_questions(x, u, c, D0, f)]
    facts = list(map(hyp, hs))
    ready = split(law(lists, *vs[:5], *facts[:8]), 4)

    def grid(g):
        X = matrix_term(x, u, g)

        def edit(t, v):
            tag, args = locate(t)
            if tag == 238 and len(args) == 3:
                return X(*args, v)
            if tag in (51, 52) and len(args) == 5:
                return matrix_id(g)(tag - 51, *args, v)
            return R(t, v)
        proof = expand.copy('product_trees', edit)
        out = at(proof, row(x), u, length(x, g), c, D0, f)
        for p in (proj(ready[g], 1), *facts[8 + 2 * g:10 + 2 * g]):
            distinguish(-W.expr[out.f][1], p.f)
            out = use(out, p)
        return out
    return gens(vs, intros(hs, pack(*map(grid, range(4)))))


if __name__ == '__main__':
    certify(prove)
