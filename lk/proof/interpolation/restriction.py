"""Restrict a packed univariate polynomial to a quadratic, for all k with 2k<=h."""
from quadratic import *
import quadratic as Q0


def load_restriction(path, source='quadratic'):
    global h, q, K, Z, O, cap
    Q0.load_quad(path, source)
    h, q, K, Z, O, cap = AP.h, AP.q, AP.K, W.Z, W.O, AP.cap


def substep(p, k, lk, P, c, y, a, b):
    v, l = p.arg(c)
    step = use(at(Q0.rule, k), lk)
    proved = many(step, p.code(P), (v, l), p.arg(y), p.arg(a), p.arg(b))
    new = plus(v, times(curve(y, p.t, a, b), ev(P, k, p.t)))
    return p.bind(proved, suc(suc(k)), new)


def restriction():
    d, P, y, a, b, R, t, i, X = vv(1910, 9)
    L = hyp(LT(twice(d), cap))
    width = D.from_succ(twice(d), h, L)
    enough = le_le(D.in_sum(d, d), width)
    C = curve(y, t, a, b)
    val = lambda j: ev(P, j, C)
    claim = lambda j: word_rule(t, R, twice(j), val(j))

    def base(_):
        p = Program(t, at0())
        Y = p.const(dig(P, Z))
        proof = p.finish(word_rule(t, R, Z, val(Z)), Y, Z, val(Z), lambda s: [begin(s, P, C)])
        return rw(flip(pa(1, Z)), lambda w: word_rule(t, R, w, val(Z)), proof)

    def step(lt, cond, prev):
        ih = lt_le(lt, enough)
        r = twice(i)
        shift = combine(lift(pa(2, i, i, O), suc), lift(pa(3, i, suc(i)), suc), pa(2, suc(i), i, O))
        le = D.from_succ(suc(i), d, cond)
        upper = left(flip(shift), le_le(plus_bounds(le, le), width))
        room = le_lt(pa(15, suc(r)), use(at(D.pred, suc(r), h), D.bounded_succ(upper)))
        ri = lt_trans(at(D.gt, r), room)

        def got(lx, info):
            p = Program(t, lx, lt_trans(ih, at(D.gt, h)), add_lt(ih, O), lt_trans(ri, at(D.gt, h)), add_lt(room, O))
            p.assume(X, r, val(i), info)
            Y = substep(p, r, room, X, dig(P, suc(i)), y, a, b)
            k = suc(suc(r))
            goal = word_rule(t, R, k, val(suc(i)))
            out = p.finish(goal, Y, k, val(suc(i)), lambda s: [advance(s, P, i, C, ih)])
            return rw(shift, lambda w: word_rule(t, R, w, val(suc(i))), out)
        return get(prev, X, got)
    facts = prefix_induction(i, d, claim, base, step)
    result = inst(facts, d, at(D.gt, d))
    return gen(d, intro(L.f, S.close([(P, K), (y, q), (a, q), (b, q)], result)))


if __name__ == '__main__':
    import sys
    load_restriction(sys.argv[1])
    W.finish(S.theorem(pair(E0.prev, restriction())))
