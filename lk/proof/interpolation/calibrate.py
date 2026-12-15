"""One more prescribed zero, preserving a distinguished value of one."""
from product import *
from curves import nzsum


def load_cal(path, source='product'):
    global h, q, K, Z, O, cap
    load_product(path, source)
    h, q, K, Z, O, cap = AP.h, AP.q, AP.K, W.Z, W.O, AP.cap


def calibrate():
    i, P, j, z, R, t = vv(1940, 6)
    li = hyp(LT(i, h))
    ii = lt_trans(li, at(D.gt, h))
    si = add_lt(li, O)
    ne = hyp(-EQ(j, z))
    peak = hyp(eqn(ev(P, i, j), O))
    zero = lambda X, d, t: eqn(ev(X, d, t), Z)
    carry = Ball(t, q, IF(zero(P, i, t), zero(R, suc(i), t)))
    goal = Bex(R, K, conj(eqn(ev(R, suc(i), j), O), zero(R, suc(i), z), carry))
    s = scope(ii, si, start=2350)
    r, unit = s.inverse(plus(j, z), nzsum(s, j, z, ne))
    p = Program(t, ii, si, s.bounds[r])
    Y = p.mix(suc(i), si, r, p.append(P, i, li, Z), times(r, z), p.lift(P, i, li))
    rhs = lambda t: times(times(plus(t, z), r), ev(P, i, t))
    result = p.finish(word_rule(t, R, suc(i), rhs(t)), Y, suc(i), rhs(t))
    X, lx, info = s.take(result, K)

    def value(u, t, c, *rules):
        arg = ev(X, suc(i), t)
        return u.establish(arg, c, point_read(u, t, arg, rhs(t), info), *rules)
    keep = value(s, j, O, unit, s.read_eq(ev(P, i, j), O, peak))
    kill = value(s, z, Z)
    u = s.branch()
    prev = hyp(zero(P, i, t))
    rest = value(u, t, Z, u.read_eq(ev(P, i, t), Z, prev))
    all_ = S.close([(t, q)], u.finish(rest), [prev.f])
    answer = s.finish(give(goal, X, lx, pack(keep, kill, all_)))
    return S.close([(i, h), (P, K), (j, q), (z, q)], answer, [ne.f, peak.f])


if __name__ == '__main__':
    import sys
    load_cal(sys.argv[1])
    W.finish(S.theorem(pair(E0.prev, calibrate())))
