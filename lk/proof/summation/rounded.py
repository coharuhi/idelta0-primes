"""Common-denominator rounding for neighbouring prefix reads."""
from field import *
import smooth as Y, sys


def floor_(c, p, q, a, v):
    # v = floor(c (q - p)/a). No subtraction in the formula.
    shifted = mul(c, p)
    whole = mul(c, q)
    return AND(LE(add(shifted, mul(a, v)), whole), LT(whole, add(shifted, mul(a, suc(v)))))


def build():
    c, p, q, a, v, u, w, t, x, y, z = vv(2250, 11)
    Z, O = W.Z, W.O
    pa0 = hyp(LT(Z, a))
    low = hyp(LE(p, q))
    high = hyp(LE(q, add(p, a)))

    def existence(d, e):
        goal = Bex(v, suc(c), floor_(c, p, q, a, v))

        def quot(_, ly, eq):
            left0, right0 = D.under(a, mul(c, d), pa0, x, y, ly, eq)
            align = P.link(lift(flip(e), lambda g: mul(c, g)), pa(14, c, p, d))
            first = right(flip(align), D.plus_l(mul(c, p), left0))
            second = L(flip(align), D.add_l(mul(c, p), right0))
            enough = P.cancel(le_le(first, P.scale(c, high)), mul(a, x), mul(a, c), mul(c, p))
            fit = cancel_times(pa0, enough)
            return give(goal, x, D.bounded_succ(fit), pair(first, second))
        return wrap_ex(at(use(at(D.div, a), pa0), mul(c, d)), [x, y], quot)
    present = Y.gap_le(p, q, z, low, existence)
    g = gens([c, p, q, a], intros([pa0.f, low.f, high.f], present))

    def compare(i, j):
        up = proj(hyp(floor_(c, p, q, a, i)), 1)
        lo = proj(hyp(floor_(c, p, q, a, j)), 0)
        cond = hyp(LT(i, j))
        bad = le_lt(lo, up)
        other = D.plus_l(mul(c, p), D.times_l(pa0, D.discard(i, j, cond)))
        return prove_by_contra(cond.f, bad, other)
    one = D.anti(compare(u, v), compare(v, u))
    unique = gens([c, p, q, a, v, u], intros([pa0.f, floor_(c, p, q, a, v), floor_(c, p, q, a, u)], one))

    def leaf(j):
        a, b = mul(c, p), mul(c, add(p, j))
        val = mul(c, j)
        lo = P.identity_eq(add(a, mul(O, val)), b)
        hi = H(P.identity_eq(suc(b), add(a, mul(O, suc(val)))), at(D.gt, b))
        return pair(same_le(lo), hi)
    unit = gens([c, p], pair(leaf(Z), leaf(O)))
    left0 = hyp(floor_(c, p, t, a, u))
    right0 = hyp(floor_(c, t, q, a, v))
    big = hyp(floor_(c, p, q, twice(a), w))

    def join(rev):
        if rev:
            lower = plus_bounds(proj(left0, 0), proj(right0, 0))
            upper = plus_bounds(weak_lt(proj(big, 1)), pa(15, mul(c, t)))
            low, high = add(u, v), add(twice(w), twice(O))
        else:
            lower = plus_bounds(proj(big, 0), pa(15, mul(c, t)))
            upper = plus_bounds(weak_lt(proj(left0, 1)), weak_lt(proj(right0, 1)))
            low, high = twice(w), add(add(u, v), twice(O))
        mid = add(mul(c, t), mul(c, q))
        shared = add(mul(c, p), mul(c, t))
        lower = P.adjust(lower, add(mul(a, low), shared), mid)
        upper = P.adjust(upper, mid, add(mul(a, high), shared))
        return cancel_times(pa0, P.cancel(le_le(lower, upper), mul(a, low), mul(a, high), shared))
    result = gens([c, p, t, q, a, u, v, w], intros([pa0.f, left0.f, right0.f, big.f], pair(join(False), join(True))))
    return gen(V(2250), pack(at(g, c), at(unique, c), at(unit, c), at(result, c)))


if __name__ == '__main__':
    init(sys.argv[1])
    Y.Z, Y.O = W.Z, W.O
    W.finish(build())
