"""Exact concatenation and transport of a doubling list across radix frames."""
from bitappend import *
import paired as PA


def init(path):
    A.init0(path)
    PA.Z, PA.O, PA.h, PA.B = W.Z, W.O, A.h, A.B


def concatenate():
    Z, O, h, B = W.Z, W.O, A.h, A.B
    i, j, x, y = vv(2830, 4)
    dx, dy = hyp(Y.dy(x)), hyp(Y.dy(y))
    first0 = hyp(seq(i, O, x))
    second = hyp(seq(j, O, y))
    combined = hyp(LE(add(i, j), h))
    upper = hyp(LT(mul(x, y), B))
    jh = le_le(right(pa(3, j, i), D.in_sum(j, i)), combined)
    yB = le_lt(D.factor(proj(dx, 0), y), upper)
    one = le_lt(use(pa(7, y), proj(dy, 0)), yB)

    def invariant(k, v):
        return seq(add(i, k), O, mul(x, v))
    base = rw(flip(pa(1, i)), lambda n: seq(n, O, x), first0)
    base = rw(flip(pa(10, x)), lambda v: seq(add(i, Z), O, v), base)

    def more(k, v, kh, ix, under, previous):
        small = le_lt(P.scale(x, ix), upper)
        large = L(pa(14, x, v, v), le_lt(P.scale(x, under), upper))
        kj = lt_le(at(D.gt, k), hyp(LE(suc(k), j)))
        fit = lt_le(D.add_l(i, kj), combined)
        pushed = cut(one, append(add(i, k), O, mul(x, v), fit, small, large, previous))
        correct = rw(pa(2, i, k, O), lambda n: seq(n, O, twice(mul(x, v))), pushed)
        return rw(flip(pa(14, x, v, v)), lambda z: seq(add(i, suc(k)), O, z), correct)
    done = PA.walk(j, y, second, jh, yB, base, more, invariant)
    hyp0 = [dx, dy, first0, second, combined, upper]
    return gens([*A.pars, i, j, x, y], intros([*T.frame, *[t.f for t in hyp0]], done))


def transfer():
    Z, O, h, B = W.Z, W.O, A.h, A.B
    H, B0, U, m, g, y = vv(2835, 6)

    def moved(f):
        for v, w in zip(A.pars, [H, B0, U, m]):
            f = W.sub(f, v, w)
        return f
    frame = list(map(moved, T.frame))

    def target(k, z):
        return moved(seq(k, O, z))
    k, z = vv(2841, 2)
    legal = hyp(LT(k, h))
    fit = hyp(LT(z, B))
    dbl = hyp(LT(twice(z), B))
    init = first(O, hyp(LT(O, B)))
    step = append(k, O, z, legal, fit, dbl, hyp(seq(k, O, z)))
    initial = gens(A.pars, intros([*T.frame, LT(O, B)], init))
    next0 = gens([*A.pars, k, z], intros([*T.frame, LT(O, B), legal.f, fit.f, dbl.f, seq(k, O, z)], step))
    dy, gh, gy, yB, yB0, sg = map(hyp, [Y.dy(y), LE(g, h), LE(g, H), LT(y, B), LT(y, B0), seq(g, O, y)])
    one = le_lt(use(pa(7, y), proj(dy, 0)), yB0)
    facts = [*map(hyp, frame), one]
    base = apply(at(initial, H, B0, U, m), *facts)

    def more(k, v, kh, ix, under, previous):
        kj = lt_le(at(D.gt, k), hyp(LE(suc(k), g)))
        return apply(at(next0, H, B0, U, m, k, v), *facts, lt_le(kj, gy), le_lt(ix, yB0), le_lt(under, yB0), previous)
    done = PA.walk(g, y, sg, gh, yB, base, more, target)
    hs = [*T.frame, *frame, dy.f, gh.f, gy.f, yB.f, yB0.f, sg.f]
    return gens([*A.pars, H, B0, U, m, g, y], intros(hs, done))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(gens(A.pars, pair(at(concatenate(), *A.pars), at(transfer(), *A.pars))))
