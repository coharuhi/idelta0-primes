"""Agreement at the d+1 grid points forces agreement everywhere."""
from quotient import *


def load_det(path, source='quotient'):
    global h, q, K, Z, O, cap
    load_quotient(path, source)
    h, q, K, Z, O, cap = AP.h, AP.q, AP.K, W.Z, W.O, AP.cap


def same_at(P, Q, k, t):
    return eqn(ev(P, k, t), ev(Q, k, t))


def determined():
    d, P, Q, j, t, i = vv(1986, 6)
    dc = carg(d)[1]
    dq = qarg(d)[1]
    small = lambda k: Ball(j, suc(k), same_at(P, Q, k, j))
    claim = lambda k: Ball(P, K, Ball(Q, K, IF(small(k), Ball(t, q, same_at(P, Q, k, t)))))

    def finish(k, pr):
        return S.close([(P, K), (Q, K)], S.close([(t, q)], pr), [small(k)])

    def zero(_):
        s = scope(at0())
        z = inst(hyp(small(Z)), Z, at(D.zgt, Z))
        p = s.read_eq(ev(P, Z, Z), ev(Q, Z, Z), z)
        a, b = ev(P, Z, t), ev(Q, Z, t)
        e = s.through(a, p, b, begin(s, P, t), begin(s, Q, t), begin(s, P, Z), begin(s, Q, Z))
        return finish(Z, s.finish(s.write(a, b, e)))

    def step(lt, cond, prev):
        ih = lt_le(lt, D.from_succ(d, h, dc))
        k = suc(i)
        kq = restrict(k, d, cond, dq)
        s = scope(lt_trans(ih, at(D.gt, h)), add_lt(ih, O), kq)

        def divide(P):
            return s.take(many(E0.pieces['quotient'], (i, ih), karg(P), (k, kq)), K)
        X, lx, l = divide(P)
        Y, ly, r = divide(Q)
        values = hyp(small(k))
        common = s.read_eq(ev(P, k, k), ev(Q, k, k), inst(values, k, at(D.gt, k)))

        def expand(u, t):
            return (point_read(u, t, ev(P, k, t), divided(P, i, k, X, t), l),
                    point_read(u, t, ev(Q, k, t), divided(Q, i, k, Y, t), r))
        jj = through(j, i)
        u = s.branch(lt_trans(jj, kq))
        value = u.read_eq(ev(P, k, j), ev(Q, k, j), inst(values, j, lt_trans(jj, at(D.gt, k))))
        x, y = ev(X, i, j), ev(Y, i, j)
        f = plus(j, k)
        # Add the two known equalities. Divide out the nonzero factor j+k.
        product = u.through(times(f, x), u.add(value, common), times(f, y), *expand(u, j))
        eq = u.cancel(f, u.val(x), u.val(y), nzsum(u, j, k, apart(jj)), product)
        down = S.close([(j, k)], u.finish(u.write(x, y, eq)))
        all_ = use(many(prev, (X, lx), (Y, ly)), down)
        v = s.branch()
        same = point_read(v, t, ev(X, i, t), ev(Y, i, t), all_)
        out = v.establish(ev(P, k, t), ev(Q, k, t), *expand(v, t), same, common)
        return finish(k, s.finish(v.finish(out)))
    result = inst(prefix_induction(i, d, claim, zero, step), d, at(D.gt, d))
    return S.close([(d, cap)], intro(dq.f, result))


if __name__ == '__main__':
    import sys
    load_det(sys.argv[1])
    W.finish(S.theorem(pair(E0.prev, determined())))
