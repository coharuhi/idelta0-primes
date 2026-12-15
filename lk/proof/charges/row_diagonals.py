"""Both unsigned components of the sum of individual squares are total and single valued."""
from meanbase import *


def prove():
    x, c = vv(2300, 2)
    p, q, r, s = vv(2305, 4)
    j, v, w = V(3402), V(3404), V(3405)
    f = lambda i, a, b: tagged(232, [i, a], b)
    hs = [*guards(x, cell(c)), *pair_hs(x, c, f)]
    *fr, full, one = map(hyp, hs)
    lj = hyp(LT(j, x))

    def solve(side):
        val = diagonal(f, c, side)
        M = cell(c)
        b = suc(M)

        def take(lp, lq, record):
            a, d = last_le(lp), last_le(lq)
            upper = plus_bounds(prod_bound(a, d if side else a), prod_bound(d, a if side else d))
            t = square_terms(side, p, q)
            raw = witness(val(j, t), p, lp, q, lq, pair(record, refl(t)))
            return give(Bex(V(3403), b, val(j, V(3403))), t, under(upper), raw)
        all0 = intro_all([(j, x)], wrap_ex(inst(full, j, lj), [p, q], take))

        def compare(lp, lq, left):
            def other(lr, ls, right):
                have, e = split(left)
                got, g = split(right)
                eqs = apply(many(one, (j, lj), (p, lp), (q, lq), (r, lr), (s, ls)), have, got)
                ep, eq = split(eqs)
                return combine(e, lift(ep, lambda t: square_terms(side, t, q)),
                               lift(eq, lambda t: square_terms(side, r, t)), flip(g))
            return wrap_ex(hyp(val(j, w)), [r, s], other)
        law0 = wrap_ex(hyp(val(j, v)), [p, q], compare)
        only = intro_all([(j, x), (v, b), (w, b)], intros([val(j, v), val(j, w)], law0))
        exists, same, *_ = prefix(x, M, val, fr, all0, only)
        return [at(exists, x), at(same, x)]
    return gens([*frame(), x, c], intros(hs, pack(*solve(0), *solve(1))))


if __name__ == '__main__':
    run(prove)
