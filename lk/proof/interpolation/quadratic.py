"""One polynomial Horner step with a quadratic argument and a scalar digit."""
from linear import *
import linear as LN


def load_quad(path, source='linear'):
    global h, q, K, Z, O, cap, rule
    LN.load_linear(path, source)
    h, q, K, Z, O, cap = AP.h, AP.q, AP.K, W.Z, W.O, AP.cap
    if 'quadratic' in E0.pieces:
        rule = E0.pieces['quadratic']


def curve(y, t, a, b):
    return plus(y, times(t, plus(a, times(t, b))))


def quadratic():
    k, P, c, y, a, b, R, t = vv(1900, 8)
    k1, k2 = suc(k), suc(suc(k))
    fits = hyp(LT(k1, h))
    lt = lt_trans(at(D.gt, k), fits)
    l0, l1, l2 = lt_trans(lt, at(D.gt, h)), add_lt(lt, O), add_lt(fits, O)
    p = Program(t, l0, l1, l2)
    Bp = p.mix(k, l0, b, P, Z, P)
    P1 = p.lift(P, k, lt)
    mid = p.mix(k1, l1, a, P1, O, p.append(Bp, k, lt, Z))
    P2 = p.lift(P1, k1, fits)
    result = p.mix(k2, l2, y, P2, O, p.append(mid, k1, fits, c))
    expr = plus(c, times(curve(y, t, a, b), ev(P, k, t)))
    target = word_rule(t, R, k2, expr)
    ans = p.finish(target, result, k2, expr)
    return gen(k, intro(fits.f, S.close([(P, K), (c, q), (y, q), (a, q), (b, q)], ans)))


if __name__ == '__main__':
    import sys
    load_quad(sys.argv[1])
    W.finish(S.theorem(pair(E0.prev, quadratic())))
