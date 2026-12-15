"""One unsigned list for each sign, two more for the diagonal, with their actual point values."""
from grid_cells import *


def col_bound(c, col):
    return c if col < 2 else cell(c)


def col_term(col, p, q):
    return [p, q][col] if col < 2 else square_terms(col - 2, p, q)


def col_graph(c, X, y, col):
    if col < 2:
        return lambda i, v: single(c, X, col, i, y, v)
    return diagonal(lambda i, p, q: X(i, y, p, q), c, col - 2)


def col_sum(K, c, X, y, col, v, frm=None):
    return scan(K, col_bound(c, col), col_graph(c, X, y, col), K, v, frm=frm)


def prove():
    K, u, c, y = vs = vv(1052, 4)
    i, t, v, w = vv(3402, 4)
    p, q, r, s = vv(1056, 4)
    cap = suc(c)
    hs = [*list_rules(K, u, c, signed0), LT(y, u)]
    full, one, ly = map(hyp, hs)
    li = hyp(LT(i, K))
    at_i = many(full, (i, li), (y, ly))
    single0 = many(one, (i, li), (y, ly))
    rel = signed0(i, y, p, q)
    lp, lq = hyp(LT(p, cap)), hyp(LT(q, cap))

    def select(col):
        def val(a, b):
            return col_term(col, a, b)
        f = col_graph(c, signed0, y, col)

        def record(lp, lq, g):
            if col < 2:
                t = [q, p][col]
                lt = [lq, lp][col]
                return [lp, lq][col], give(f(i, val(p, q)), t, lt, g)
            a, b = last_le(lp), last_le(lq)
            left, right = (b, a) if col == 3 else (a, b)
            bound = under(plus_bounds(prod_bound(a, left), prod_bound(b, right)))
            test = intro_exists(f(i, val(p, q)), [(p, lp), (q, lq)], pair(g, refl(val(p, q))))
            return bound, test
        point = intro_all([(i, K), *ran([p, q], cap)], intro(rel, pair(*record(lp, lq, hyp(rel)))))
        b = suc(col_bound(c, col))

        def ready(lp, lq, g):
            return give(Bex(t, b, f(i, t)), val(p, q), *record(lp, lq, g))
        exists = intro_all([(i, K)], wrap_ex(at_i, [p, q], ready))

        def unique(x, lx):
            if col < 2:
                def take(lr, raw):
                    samples = [(x, lx), (r, lr)]
                    if col:
                        samples.reverse()
                    return proj(apply(many(single0, *samples, (p, lp), (q, lq)), raw, hyp(rel)), col)
                return get(hyp(f(i, x)), r, take)

            def take(lr, ls, raw):
                g, e = split(raw)
                a, b = split(apply(many(single0, (r, lr), (s, ls), (p, lp), (q, lq)), g, hyp(rel)))
                return combine(e, lift(a, lambda t: val(t, s)), lift(b, lambda t: val(p, t)))
            return wrap_ex(hyp(f(i, x)), [r, s], take)

        def compare(lp0, lq0, pr):
            eq = trans(unique(v, hyp(LT(v, b))), flip(unique(w, hyp(LT(w, b)))))
            return cut(pr, cut(lp0, cut(lq0, eq)))
        same = intro_all([(i, K), (v, b), (w, b)], intros([f(i, v), f(i, w)], wrap_ex(at_i, [p, q], compare)))
        return pack(exists, same, point)
    return gens(vs, intros(hs, pack(*map(select, range(4)))))


if __name__ == '__main__':
    run(prove)
