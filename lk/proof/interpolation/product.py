"""Polynomial multiplication using the Horner recurrence instead of convolution."""
from restriction import *
import restriction as RR


def load_product(path, source='restriction'):
    global h, q, K, Z, O, cap, grow_, mul_
    RR.load_restriction(path, source)
    h, q, K, Z, O, cap = AP.h, AP.q, AP.K, W.Z, W.O, AP.cap
    if 'product' in E0.pieces:
        grow_, mul_ = split(E0.pieces['product'])


def grow():
    d, k, P, R, t, i, X = vv(1920, 7)
    room = carg(k)[1]
    ge = hyp(LE(d, k))
    degree = lambda i: add(d, i)
    expr = ev(P, d, t)
    remains = V(1927)
    step_limit = LE(degree(i), k)
    goal = lambda j: word_rule(t, R, j, expr)

    def clause(j):
        return IF(LE(degree(j), k), goal(degree(j)))
    given = hyp(LE(degree(Z), k))
    rhs = point(t, expr, expr)
    s = scope(le_lt(ge, room))
    zero = expression_result(goal(d), P, karg(P)[1], t, s, s.establish(expr, expr))
    base = intro(given.f, rw(flip(pa(1, d)), goal, zero))
    bound = hyp(LE(degree(suc(i)), k))
    r = degree(i)
    la = left(flip(pa(2, d, i, O)), bound)
    less = lt_le(at(D.gt, r), la)
    prev = use(hyp(clause(i)), weak_lt(less))

    def got(lx, f):
        ih = lt_le(less, D.from_succ(k, h, room))
        p = Program(t, lx, le_lt(ge, room), lt_trans(ih, at(D.gt, h)), add_lt(ih, O))
        p.assume(X, r, expr, f)
        Y = p.lift(X, r, ih)
        return p.finish(goal(suc(r)), Y, suc(r), expr)
    step = intro(bound.f, rw(pa(2, d, i, O), goal, get(prev, X, got)))
    all_ = induction(i, clause(i), base, step)

    def take(w, e):
        result = use(at(all_, w), right(e, pa(15, degree(w))))
        return rw(e, goal, result)
    import smooth as AS
    answer = AS.gap_le(d, k, remains, ge, take)
    return S.close([(d, cap), (k, cap), (P, K)], answer, [ge.f])


def product():
    d, e, P, Q, R, t, i, X = vv(1930, 8)
    room = hyp(LT(add(e, d), cap))
    le = le_lt(D.in_sum(e, d), room)
    ld = le_lt(right(pa(3, d, e), D.in_sum(d, e)), room)
    val = lambda i: times(ev(P, i, t), ev(Q, e, t))
    goal = lambda degree, i: word_rule(t, R, degree, val(i))
    claim = lambda i: goal(add(e, i), i)

    def base(_):
        p = Program(t, at0(), le)
        Y = p.mix(e, le, dig(P, Z), Q, Z, Q)
        zero = p.finish(goal(e, Z), Y, e, val(Z), lambda s: [begin(s, P, t)])
        return rw(flip(pa(1, e)), lambda z: goal(z, Z), zero)

    def step(lt, cond, prev):
        r = add(e, i)
        ri = D.add_l(e, lt)
        ih = lt_le(lt, D.from_succ(d, h, ld))
        lh = lt_le(ri, D.from_succ(add(e, d), h, room))
        sr = add_lt(lh, O)

        def got(lx, info):
            p = Program(t, lx, le, lt_trans(ih, at(D.gt, h)), add_lt(ih, O),
                      lt_trans(lh, at(D.gt, h)), sr)
            p.assume(X, r, val(i), info)
            left_ = p.append(X, r, lh, Z)
            ge = le_le(D.in_sum(e, i), weak_lt(at(D.gt, r)))
            qnew = use(many(grow_, (e, le), (suc(r), sr), p.code(Q)), ge)
            right_ = p.bind(qnew, suc(r), ev(Q, e, t))
            Y = p.mix(suc(r), sr, O, left_, dig(P, suc(i)), right_)
            ans = p.finish(goal(suc(r), suc(i)), Y, suc(r), val(suc(i)),
                          lambda s: [advance(s, P, i, t, ih)])
            return rw(pa(2, e, i, O), lambda z: goal(z, suc(i)), ans)
        return get(prev, X, got)
    pr = inst(prefix_induction(i, d, claim, base, step), d, at(D.gt, d))
    return gens([d, e], intro(room.f, S.close([(P, K), (Q, K)], pr)))


if __name__ == '__main__':
    import sys
    load_product(sys.argv[1])
    grow_ = grow()
    W.finish(S.theorem(pair(E0.prev, pair(grow_, product()))))
