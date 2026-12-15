"""One polynomial, chosen before t, factors P(t) + P(z) at every t."""
from grid import *


def load_quotient(path, source='grid'):
    global h, q, K, Z, O, cap
    load_interp(path, source)
    h, q, K, Z, O, cap = AP.h, AP.q, AP.K, W.Z, W.O, AP.cap


def divided(P, i, z, X, t):
    return plus(ev(P, suc(i), z), times(plus(t, z), ev(X, i, t)))


def quotient():
    d, P, z, X, t, i = vv(1980, 6)
    room = hyp(LT(d, h))
    statement = lambda i, X, t: eqn(ev(P, suc(i), t), divided(P, i, z, X, t))
    claim = lambda i: Bex(X, K, Ball(t, q, statement(i, X, t)))

    def zero(_):
        lz = le_lt(pa(5, d), room)
        s = scope(at0(), add_lt(lz, O))
        value = s.establish(ev(P, suc(Z), t), divided(P, Z, z, P, t),
             advance(s, P, Z, t, lz), advance(s, P, Z, z, lz), begin(s, P, t), begin(s, P, z))
        return expression_result(claim(Z), P, karg(P)[1], t, s, value)

    def step(lt, cond, prev):
        ih = lt_trans(lt, room)
        kh = le_lt(D.discard(i, d, lt), room)
        k = suc(i)
        s = scope(lt_trans(ih, at(D.gt, h)), add_lt(ih, O), add_lt(kh, O))
        Q, lq, identity_ = s.take(prev, K)
        c, lc = s.arg(ev(P, k, z))
        Y, ly, rule = s.take(many(AP.tail, (i, ih), (Q, lq), (c, lc)), K)
        u = s.branch()
        old = point_read(u, t, ev(P, k, t), divided(P, i, z, Q, t), identity_)
        coeff = point_read(u, t, ev(Y, k, t), plus(c, times(t, ev(Q, i, t))), rule)
        proof = u.establish(ev(P, suc(k), t), divided(P, k, z, Y, t),
                   advance(u, P, k, t, kh), advance(u, P, k, z, kh), old, coeff)
        return s.finish(expression_result(claim(k), Y, ly, t, u, proof))
    result = inst(prefix_induction(i, d, claim, zero, step), d, at(D.gt, d))
    return S.close([(d, h), (P, K), (z, q)], result)


if __name__ == '__main__':
    import sys
    load_quotient(sys.argv[1])
    W.finish(S.theorem(pair(E0.prev, quotient())))
