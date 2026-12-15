"""One fixed list of 32 variables. Every index below the grid volume occurs."""
from common import *
from field import vv
import sys


def axes():
    return vv(3651, 32)


def side():
    return suc(V(3811))


def volume(s, i=32):
    v = W.O
    for _ in range(i):
        v = mul(s, v)
    return v


def number(s):
    v = W.Z
    for x in reversed(axes()):
        v = add(mul(v, s), x)
    return v


def exists(s, body):
    for x in reversed(axes()):
        body = Bex(x, s, body)
    return body


def prove():
    d, N = V(3811), V(3899)
    s = suc(d)
    p = at(D.zgt, d)
    div = use(at(D.div, s), p)
    start = hyp(LT(N, volume(s)))
    goal = exists(s, EQ(N, number(s)))

    def step(v, lt, i, bound, steps):
        if i == 32:
            eq = D.anti(D.from_succ(v, W.Z, H(flip(trans(pa(3, W.Z, W.O), pa(1, W.O))), lt)), pa(5, v))
            for e in reversed(steps):
                _, q, r = W.expr[D.data(e)[1]]
                q = W.expr[q][2]
                eq = combine(e, lift(pa(12, s, q), lambda z: add(z, r)), lift(eq, lambda z: add(mul(z, s), r)))
            return intro_exists(goal, bound, eq)
        q, r = V(3900 + i), axes()[i]
        tail = volume(s, 31 - i)

        def pair_seen(_, lr, e):
            lo, _ = D.under(s, v, p, q, r, lr, e)
            large = hyp(LE(tail, q))
            bad = le_le(D.times_l(p, large), lo)
            small = prove_by_contra(large.f, lt, bad)
            return step(q, small, i + 1, bound + [(r, lr)], steps + [e])
        return wrap_ex(at(div, v), [q, r], pair_seen)
    all_codes = gen(N, intro(start.f, step(N, start, 0, [], [])))
    # Bound in the other direction with the same numeral convention.
    t = W.Z
    bound = pa(6)
    for x in reversed(axes()):
        _v, ub = D.data(bound)
        first = L(lift(pa(12, s, t), lambda z: add(z, x)), D.add_l(mul(s, t), hyp(LT(x, s))))
        bound = lt_le(H(flip(D.succmul(s, t)), first), D.times_l(p, D.discard(t, ub, bound)))
        t = add(mul(t, s), x)
    small = intro_all([(x, s) for x in axes()], bound)
    return gen(d, pair(all_codes, small))


if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    setup(sys.argv[1])
    W.finish(prove())
