"""One polynomial works for every valid choice of the column interpolant."""
import matrix as M
from matrix import *


def columns_result():
    d, e, y, a, b, j, t, A, P, X, G, i = M.d, M.e, M.y, M.a, M.b, M.j, M.t, M.A, M.P, M.X, M.G, M.i
    K, q, deg = M.K, M.q, M.deg

    def goal(T):
        return for_columns(Ball(G, K, IF(fits(G, d, A, j), at_curve(T, G))))
    s = context()
    source = use(many(apply(at(E0.pieces['matrix'], d, e), M.room, M.dq),
                         qarg(y), qarg(a), qarg(b)), hyp(rows()))
    T, lt, rule = s.take(source, K)
    u = s.branch()
    C, lc, info = u.take(select(rule), K)
    known, value = split(info)
    fit = hyp(fits(G, d, A, j))
    equal = use(inst(E0.pieces['determined'], d, M.dc), M.dq)
    p = many(equal, (C, lc), karg(G))
    l = through(j, d)
    v = u.branch(restrict(j, d, l, M.dq), restrict(j, d, l, M.dc))
    left_ = v.read_eq(ev(C, d, j), dig(A, j), inst(known, j, l))
    right_ = v.read_eq(ev(G, d, j), dig(A, j), inst(fit, j, l))
    same = v.write(ev(C, d, j), ev(G, d, j), trans(left_, flip(right_)))
    local = S.close([(j, suc(d))], v.finish(same))
    everywhere = use(p, rebind(local, (V(1989), suc(d))))
    c = u.val(cv(t))
    match = point_read(u, c, ev(C, d, c), ev(G, d, c), everywhere)
    out = u.establish(ev(T, deg, t), ev(G, d, cv(t)),
            u.read_eq(ev(T, deg, t), ev(C, d, cv(t)), value), match)
    proved = columns(S.close([(G, K)], u.finish(out), [fit.f]))
    return close_matrix(s.finish(give(Bex(X, K, goal(X)), T, lt, proved)))


if __name__ == '__main__':
    import sys
    load_matrix(sys.argv[1], 'matrix')
    W.finish(S.theorem(pair(E0.prev, columns_result())))
