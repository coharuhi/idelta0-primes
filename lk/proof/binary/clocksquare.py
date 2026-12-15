"""One fixed squaring of the range and of the bound for a clock table."""
from clockbudget import *


def prove():
    a, r, t, v, w, y = vv(3642, 6)
    d = V(3630)
    big, da, dr, old = map(hyp, [LT(W.O, a), dy(a), dy(r), covers(a, r, t)])
    pr = proj(dr, 0)
    _, product, _, _ = split(law(previous('clockmarks'), a, big, da), 4)
    goal = exists(a, d, mul(t, t))
    upper = hyp(LT(d, suc(mul(r, r))))
    dd = hyp(dy(d))

    def inside(short):
        def read(lv, p):
            pv = proj(proj(proj(p, 0), 0), 0)
            fit = le_le(last_le(lv), D.factor(lt_le(pv, last_le(lv)), t))
            return give(goal, v, under(fit), p)
        return get(covered(old, d, dd, short), v, read)

    def outside(long):
        def split0(_, e):
            small = cancel_times(pr, left(flip(e), last_le(upper)))
            dy0 = law(E0.divisor(), d, r, y, dd, e)

            def merge(lv, p, lw, q):
                tag = rw(e, lambda u: tick(a, u, mul(v, w)), law(product, r, y, v, w, p, q))
                fit = le_le(right(pa(12, w, t), left(pa(12, w, v), P.scale(w, last_le(lv)))), P.scale(t, last_le(lw)))
                return give(goal, mul(v, w), under(fit), tag)
            return get(covered(old, r, dr, pa(15, r)), v, lambda *ar: get(covered(old, y, dy0, small), w, lambda *bs: merge(*ar, *bs)))
        return get(law(E0.divide(row.half), r, d, weak_lt(long), dr, dd), y, split0)
    result = by_cases(LT(r, d), outside, inside)
    all0 = intro_all([(d, suc(mul(r, r)))], intro(dd.f, result))
    return gens([a, r, t], intros([big.f, da.f, dr.f, old.f], all0))


if __name__ == '__main__':
    main(prove)
