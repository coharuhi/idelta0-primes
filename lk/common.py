"""Small derived rules for the untrusted writer. No new proof instructions."""
from write import *
import write as W
from arithmetic import pa, basics, tri, lt_trans, add_lt, gap
import digits as D
from digits import LE, lift, combine, L, H, left, right, weak_lt, with_le, lt_le, le_lt, le_le
from blocks import intro_exists


def setup(path):
    W.run(path)
    D.Z, D.O = W.Z, W.O
    D.pred, D.last, D.gt, D.zgt = basics()
    x, y = V(78), V(79)
    D.DISC = gens([x, y], intro(LT(x, y), gap(x, y, hyp(LT(x, y)))))
    D.div = D.division()


def add_pos_left(x, p):
    return L(pa(1, x), D.add_l(x, p))


def twice(t):
    return add(t, t)


def twice_lt(lt):
    a, b = D.data(lt)
    return lt_trans(add_lt(lt, a), D.add_l(b, lt))


def twice_pos(pos):
    return L(pa(1, W.Z), twice_lt(pos))


def cancel_left(e, p, q):
    # e : c+p = c+q
    c = W.expr[D.data(e)[0]][1]

    def fail(lt, eq):
        bad = L(eq, D.add_l(c, lt))
        return absurd(bad, pa(15, D.data(bad)[0]), EQ(p, q))
    return tri(p, q, lambda a: fail(a, e), lambda eq: eq, lambda a: fail(a, flip(e)))


def distribute_right(a, b, c):
    return combine(pa(12, add(a, b), c), pa(14, c, a, b), lift(pa(12, c, a), lambda u: add(u, mul(c, b))),
                   lift(pa(12, c, b), lambda u: add(mul(a, c), u)))


def four(a, b, c, d):
    # (a+b)+(c+d)=(a+c)+(b+d)
    return combine(pa(2, a, b, add(c, d)), lift(flip(pa(2, b, c, d)), lambda u: add(a, u)),
                   lift(pa(3, b, c), lambda u: add(a, add(u, d))),
                   lift(pa(2, c, b, d), lambda u: add(a, u)), flip(pa(2, a, c, add(b, d))))


def reject(p, goal):
    return absurd(p, pa(15, D.data(p)[0]), goal)


def intro_all(args, p):
    for x, b in reversed(args):
        p = gen(x, intro(LT(x, b), p))
    return p


def prove_by_contra(negated_hyp, yes, no):
    assert yes.f == -no.f
    # Return the opposite of the extra assumption from two incompatible facts.
    desired = -negated_hyp
    k = line('cut', yes.n, no.n, yes.f)
    k = contract(k, yes.ctx & no.ctx)
    other = yes.ctx | no.ctx
    if negated_hyp not in other:
        k = line('w', k, desired)
    return Fact(desired, other - {negated_hyp}, k)


def wrap_ex(p, lst, fn):
    if not lst:
        return fn(p)
    t, *more = lst
    return get(p, t, lambda bound, body: wrap_ex(body, more, lambda *facts: fn(bound, *facts)))


def plus_bounds(l, r):
    # a<=b and c<=d yield a+c<=b+d
    b, a = D.data(l)
    d, c = D.data(r)
    return le_le(D.add_r(l, c), D.plus_l(b, r))


def cancel_times(pos, le):
    # kx<=ky and k>0
    ky, kx = D.data(le)
    _, k, x = W.expr[kx]
    assert W.expr[ky][1] == k and D.data(pos)[1] == k
    y = W.expr[ky][2]
    h = hyp(LT(y, x))
    return prove_by_contra(h.f, D.mul_l(pos, h), le)


def same_le(e):
    return right(e, pa(15, D.data(e)[0]))


def caseZero(t, fn0, fnpos):
    return tri(W.Z, t, fnpos, fn0, lambda neg: absurd(neg, pa(5, t), fn0(hyp(EQ(W.Z, t))).f))
