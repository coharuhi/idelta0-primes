"""Both direct components and both diagonal entries can be read from one pair."""
from grid_exact import *


def raw_graph(u, c, y, col, loc=mask_at, T=entry):
    F = components(u, y, loc, T)
    return channel_of(F, col) if col < 2 else diagonal(F, c, col - 2)


def restrict(f, lane):
    return lambda i, v: f(index(i, lane), v)


def list_columns(X):
    def edit(t, v):
        tag, args = locate(t)
        if tag == 238 and len(args) == 3:
            return X(*args, v)
        return R(t, v)
    return expand.copy('grid_columns', edit)


def prove():
    n, u, c, y = vs = vv(1100, 4)
    X = matrix_term(W.Z, u, 3)
    hs = [*list_rules(n, u, c, X), LT(y, u)]
    full, one, ly = map(hyp, hs)
    cols = split(law(list_columns(X), n, u, c, y, full, one, ly), 4)
    i, t, v, w = vv(3402, 4)
    p, q = vv(1056, 2)
    cap = suc(c)
    li = hyp(LT(i, n))

    def select(side):
        val = raw_graph(u, c, y, side)

        def take(lp, lq, g):
            return give(Bex(t, cap, val(i, t)), [p, q][side], [lp, lq][side], proj(g, side))
        at_i = many(full, (i, li), (y, ly))
        exists = intro_all([(i, n)], wrap_ex(at_i, [p, q], take))

        def compare(lp, lq, g):
            lv, lw = hyp(LT(v, cap)), hyp(LT(w, cap))

            def fill(x):
                got = hyp(val(i, x))
                return pair(proj(g, 0), got) if side else pair(got, proj(g, 1))
            idx = [(p, lp), (v, lv), (p, lp), (w, lw)] if side else [(v, lv), (q, lq), (w, lw), (q, lq)]
            return proj(apply(many(one, (i, li), (y, ly), *idx), fill(v), fill(w)), side)
        only = intro_all([(i, n), *ran([v, w], cap)], intros([val(i, v), val(i, w)], wrap_ex(at_i, [p, q], compare)))
        raw = hyp(X(i, y, p, q))
        idx = [(i, n), *ran([p, q], cap)]
        point = intro_all(idx, intro(raw.f, pair(hyp(LT([p, q][side], cap)), proj(raw, side))))
        return pack(exists, only, point)
    return gens(vs, intros(hs, pack(select(0), select(1), *cols[2:])))


if __name__ == '__main__':
    run(prove)
