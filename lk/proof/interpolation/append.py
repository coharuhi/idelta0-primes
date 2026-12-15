"""One logical append rule for packed polynomials in descending order."""
from evaluate import *
import evaluate as E0


def load(path, src='evaluate'):
    global h, q, U, m, K, Z, O, cap, base, word, zero, head, tail
    E0.init_stage(path, src)
    h, q, U, m, K, Z, O, cap = S.h, S.q, S.U, S.m, S.K, W.Z, W.O, suc(S.h)
    base = E0.base
    if src == 'evaluate':
        return
    word = E0.pieces['append']
    head, tail = split(word)


def qarg(x):
    return S.alphabet(x)


def karg(x):
    return S.code(x)


def carg(x):
    return S.slot(x)


def at0():
    return at(D.zgt, h)


def point(t, x, y):
    return Ball(t, q, eqn(x, y))


def point_read(s, t, x, y, p):
    return s.read_eq(x, y, inst(p, *s.arg(t)))


def word_rule(t, R, d, expression):
    return Bex(R, K, point(t, ev(R, d, t), expression))


def expression_result(goal, r, lr, t, s, eq):
    return give(goal, r, lr, intro_all([(t, q)], s.finish(eq)))


def singleton():
    c, R, t = vv(1865, 3)
    goal = word_rule(t, R, Z, c)

    def got(lr, digit):
        s = scope(at0(), lr)
        calc = s.establish(ev(R, Z, t), c, begin(s, R, t), s.recognize(dig(R, Z), c, qarg(c)[1], digit))
        return expression_result(goal, R, lr, t, s, calc)
    return S.close([(c, q)], get(inst(S.initial, *qarg(c)), R, got))


def through(i, k):
    return hyp(LT(i, suc(k)))


def restrict(i, k, li, lk):
    return le_lt(D.from_succ(i, k, li), lk)


def prefix_induction(i, k, claim, zero, step):
    """Prove claim(j) through k, under the explicit guards j <= k."""

    def inv(t):
        return IF(LT(t, suc(k)), claim(t))
    pre = intro(LT(W.Z, suc(k)), zero(at(D.zgt, k)))
    cond = through(suc(i), k)
    lt = use(at(D.pred, i, k), cond)
    prev = use(hyp(inv(i)), lt_trans(lt, at(D.gt, k)))
    post = intro(cond.f, step(lt, cond, prev))
    return induction(i, inv(i), pre, post)


def preservation(P, R, k, t, lk, lr, keep):
    i = V(1875)

    def clause(j):
        return eqn(ev(R, j, t), ev(P, j, t))

    def copied(s, j, small):
        x, lx = s.arg(dig(P, j))
        read = use(many(keep, (j, small), (x, lx)), s.graph(dig(P, j)))
        return s.recognize(dig(R, j), x, lx, read)

    def init(small):
        s = scope(lr, at0())
        return s.finish(s.establish(ev(R, Z, t), ev(P, Z, t),
                        begin(s, R, t), begin(s, P, t), copied(s, Z, small)))

    def step(less, cond, prev):
        ih = lt_trans(less, lk)
        s = scope(lr, lt_trans(ih, at(D.gt, h)), add_lt(ih, O))
        return s.finish(s.establish(ev(R, suc(i), t), ev(P, suc(i), t),
              advance(s, R, i, t, ih), advance(s, P, i, t, ih),
              s.read_eq(ev(R, i, t), ev(P, i, t), prev), copied(s, suc(i), cond)))
    return inst(prefix_induction(i, k, clause, init, step), k, at(D.gt, k))


def append():
    k, P, c, R, t = vv(1870, 5)
    lk = hyp(LT(k, h))
    term = plus(c, times(t, ev(P, k, t)))
    goal = word_rule(t, R, suc(k), term)

    def wrote(lr, data):
        d, keep = split(data)
        same = preservation(P, R, k, t, lk, lr, keep)
        s = scope(lr, add_lt(lk, O), lt_trans(lk, at(D.gt, h)))
        result = s.establish(ev(R, suc(k), t), term, advance(s, R, k, t, lk),
            s.recognize(dig(R, suc(k)), c, qarg(c)[1], d), s.read_eq(ev(R, k, t), ev(P, k, t), same))
        return expression_result(goal, R, lr, t, s, result)
    return S.close([(k, h), (P, K), (c, q)], get(many(S.update, (k, lk), karg(P), qarg(c)), R, wrote))


def prove():
    return S.theorem(pair(base, pair(singleton(), append())))


if __name__ == '__main__':
    import sys
    load(sys.argv[1])
    W.finish(prove())
