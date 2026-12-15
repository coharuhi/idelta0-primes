"""Fit prescribed values on the entire initial segment [0,d]."""
from basis import *


def load_interp(path, source='basis'):
    global h, q, K, Z, O, cap
    load_basis(path, source)
    h, q, K, Z, O, cap = AP.h, AP.q, AP.K, W.Z, W.O, AP.cap


def fits_at(P, i, A, j):
    return eqn(ev(P, i, j), dig(A, j))


def fits(P, i, A, j):
    return Ball(j, suc(i), fits_at(P, i, A, j))


def interpolate():
    d, A, R, j, i, P = vv(1960, 6)
    claim = lambda i: Bex(R, K, fits(R, i, A, j))
    dc = carg(d)[1]
    dq = qarg(d)[1]

    def zero(_):
        s = scope(at0())
        c = dig(A, Z)
        X, lx, info = s.take(inst(AP.head, *s.arg(c)), K)
        z = s.establish(ev(X, Z, Z), c, point_read(s, Z, ev(X, Z, Z), s.val(c), info))
        e = D.anti(D.from_succ(j, Z, through(j, Z)), pa(5, j))
        row = rw(flip(e), lambda y: fits_at(X, Z, A, y), z)
        return s.finish(give(claim(Z), X, lx, S.close([(j, suc(Z))], row)))

    def step(lt, cond, prev):
        ih = lt_le(lt, D.from_succ(d, h, dc))
        k = suc(i)
        kc = add_lt(ih, O)
        kq = restrict(k, d, cond, dq)
        s = scope(kc, kq, lt_trans(ih, at(D.gt, h)))
        X, lx, old = s.take(prev, K)
        Y, ly, pad = s.take(many(LN.pad, (i, ih), (X, lx)), K)
        basis_ = use(inst(E0.pieces['basis'], k, kc), kq)
        B, lb, table = s.take(inst(basis_, k, at(D.gt, k)), K)
        peak, zeros = split(table)
        # In characteristic two, the correction is a sum.
        c, lc = s.arg(plus(dig(A, k), ev(X, i, k)))
        lin = many(LN.lin, (k, kc), (Y, ly), (B, lb), s.arg(O), (c, lc))
        T, lt_, mix_ = s.take(lin, K)

        def row(u, t, value, eq, *rules):
            term = ev(T, k, t)
            rhs = mix(O, ev(Y, k, t), c, ev(B, k, t))
            return u.establish(term, dig(A, t),
                    point_read(u, t, term, rhs, mix_), point_read(u, t, ev(Y, k, t), ev(X, i, t), pad),
                    u.read_eq(ev(B, k, t), value, eq), *rules)
        new = row(s, k, O, peak)

        def earlier(l):
            u = s.branch(lt_trans(l, kq), lt_trans(l, kc))
            killed = use(inst(zeros, j, lt_trans(l, at(D.gt, k))), apart(l))
            match = u.read_eq(ev(X, i, j), dig(A, j), inst(old, j, l))
            return u.finish(row(u, j, Z, killed, match))
        rows = last_case(through(j, k), earlier,
                      lambda e: rw(flip(e), lambda y: fits_at(T, k, A, y), new))
        return s.finish(give(claim(k), T, lt_, S.close([(j, suc(k))], rows)))
    proved = inst(prefix_induction(i, d, claim, zero, step), d, at(D.gt, d))
    return S.close([(d, cap)], intro(dq.f, S.close([(A, K)], proved)))


if __name__ == '__main__':
    import sys
    load_interp(sys.argv[1])
    W.finish(S.theorem(pair(E0.prev, interpolate())))
