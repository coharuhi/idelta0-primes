"""One tensor interpolation step with no simultaneous list of row polynomials.

R(q,...) supplies the operations. R(t,A), for t<q, selects arbitrary
columns of data. These are disjoint sections of the same predicate.
"""
from determined import *


def load_matrix(path, source='determined'):
    global h, q, K, Z, O, cap, d, e, y, a, b, j, t, A, P, X, G, i, deg, grow_, mul_, room, dq, dc, ec, wide
    load_det(path, source)
    h, q, K, Z, O, cap = AP.h, AP.q, AP.K, W.Z, W.O, AP.cap
    d, e, y, a, b, j, t, A, P, X, G, i = vv(2010, 12)
    grow_, mul_ = split(E0.pieces['product'])
    deg = add(e, twice(d))
    room = hyp(LT(deg, cap))
    dq = hyp(LT(d, q))
    ec = le_lt(D.in_sum(e, twice(d)), room)
    wide = le_lt(right(pa(3, twice(d), e), D.in_sum(twice(d), e)), room)
    dc = le_lt(D.in_sum(d, d), wide)


def cv(t):
    return curve(y, t, a, b)


def for_columns(formula):
    return Ball(t, q, Ball(A, K, IF(R(t, A), formula)))


def columns(pr):
    return S.close([(t, q), (A, K)], pr, [R(t, A)])


def select(rule):
    return use(many(rule, qarg(t), karg(A)), hyp(R(t, A)))


def rows():
    return Ball(j, suc(d), Bex(P, K, for_columns(eqn(ev(P, e, t), dig(A, j)))))


def zero_at(C, j):
    return eqn(ev(C, d, j), Z)


def at_curve(T, C):
    return eqn(ev(T, deg, t), ev(C, d, cv(t)))


def part(n, C):
    return Ball(j, suc(d), AND(IF(LT(j, n), fits_at(C, d, A, j)), IF(LE(n, j), zero_at(C, j))))


def slice_(n, T):
    return Bex(G, K, AND(part(n, G), at_curve(T, G)))


def claim(n):
    return Bex(X, K, for_columns(slice_(n, X)))


def context():
    return scope(room, wide, dc, ec, dq)


def close_matrix(pr):
    return gens([d, e], intros([room.f, dq.f], S.close([(y, q), (a, q), (b, q)], pr, [rows()])))


def start(_):
    s = context()
    B, lb, head = s.take(inst(AP.head, *s.arg(Z)), K)

    def null(r, lr):
        return s.take(use(many(grow_, (Z, at0()), (r, lr), (B, lb)), pa(5, r)), K)
    C, lc, base = null(d, dc)
    T, lt, tail = null(deg, room)

    def value(u, Y, r, pr, x):
        return [point_read(u, u.val(x), ev(Y, r, u.val(x)), ev(B, Z, u.val(x)), pr),
                point_read(u, u.val(x), ev(B, Z, u.val(x)), Z, head)]
    l = through(j, d)
    u = s.branch(at0(), restrict(j, d, l, dq))
    miss = u.finish(u.establish(ev(C, d, j), Z, *value(u, C, d, base, j)))
    vac = absurd(hyp(LT(j, Z)), pa(5, j), fits_at(C, d, A, j))
    initial = S.close([(j, suc(d))], pair(intro(LT(j, Z), vac), intro(LE(Z, j), miss)))
    v = s.branch(at0())
    eq = v.finish(v.establish(ev(T, deg, t), ev(C, d, cv(t)),
                       *value(v, T, deg, tail, t), *value(v, C, d, base, cv(t))))
    col = give(slice_(Z, T), C, lc, pair(initial, eq))
    return s.finish(give(claim(Z), T, lt, columns(col)))


def step(il, cond, prev):
    # The outer choices describe one polynomial in t. They cannot depend
    # on the column or the test point.
    iq = restrict(i, d, il, dq)
    ic = restrict(i, d, il, dc)
    s = context()
    s.provide(iq)
    s.provide(ic)
    T, lt, all_ = s.take(prev, K)
    U, lu, row = s.take(inst(hyp(rows()), i, il), K)
    basis_ = use(inst(E0.pieces['basis'], d, dc), dq)
    B, lb, table = s.take(inst(basis_, i, il), K)
    peak, off = split(table)
    restr = use(at(E0.pieces['restriction'], d), wide)
    V, lv, profile = s.take(many(restr, (B, lb), s.arg(y), s.arg(a), s.arg(b)), K)
    prod = use(at(mul_, twice(d), e), room)
    L0, ll, prod_ = s.take(many(prod, (V, lv), (U, lu)), K)
    Y, ly, total = s.take(many(LN.lin, (deg, room), (T, lt), (L0, ll), s.arg(O), s.arg(O)), K)
    # Once t and A are given, add A_i B to the old column polynomial C.
    u = s.branch()
    C, lc, before = u.take(select(all_), K)
    known, last_ = split(before)
    c, lc0 = u.arg(dig(A, i))
    N, ln, raised = u.take(many(LN.lin, (d, dc), (C, lc), (B, lb), u.arg(O), (c, lc0)), K)

    def update(v, x):
        return point_read(v, x, ev(N, d, x), mix(O, ev(C, d, x), c, ev(B, d, x)), raised)

    def grid_step():
        l = through(j, d)
        v = None
        first_, other = split(inst(known, j, l))
        k = suc(i)

        def new(ej):
            z = use(other, right(flip(ej), pa(15, i)))
            factor = rw(flip(ej), lambda w: eqn(ev(B, d, w), O), peak)
            hit = v.establish(ev(N, d, j), dig(A, j), update(v, j),
                v.read_eq(ev(C, d, j), Z, z), v.read_eq(ev(B, d, j), O, factor),
                v.recognize(dig(A, j), c, lc0, rw(flip(ej), lambda w: S.read(A, w, c), u.graph(dig(A, i)))))
            bad = absurd(L(flip(ej), at(D.gt, i)), hyp(LE(k, j)), zero_at(N, j))
            return pair(intro(LT(j, k), hit), intro(LE(k, j), bad))

        def old(ne):
            lift_ = v.calc(ev(N, d, j), ev(C, d, j), update(v, j),
                    v.read_eq(ev(B, d, j), Z, use(inst(off, j, l), ne)))
            early = last_case(through(j, i), lambda ji: use(first_, ji),
                  lambda ej: absurd(ej, ne, fits_at(C, d, A, j)))
            late = use(other, le_le(weak_lt(at(D.gt, i)), hyp(LE(k, j))))

            def same(w, p):
                return v.write(ev(N, d, j), w, trans(lift_, v.read_eq(ev(C, d, j), w, p)))
            return pair(intro(LT(j, k), same(dig(A, j), early)), intro(LE(k, j), same(Z, late)))
        # Each branch must discharge its local witnesses before the case split.
        def run(fn, p):
            nonlocal v
            v = u.branch(restrict(j, d, l, dq), restrict(j, d, l, dc))
            return v.finish(fn(p))
        out = by_cases(EQ(j, i), lambda p: run(new, p), lambda p: run(old, p))
        return S.close([(j, suc(d))], out)
    matches = grid_step()
    v = u.val(cv(t))
    along = u.establish(ev(Y, deg, t), ev(N, d, cv(t)),
         point_read(u, t, ev(Y, deg, t), mix(O, ev(T, deg, t), O, ev(L0, deg, t)), total),
         point_read(u, t, ev(L0, deg, t), times(ev(V, twice(d), t), ev(U, e, t)), prod_),
         point_read(u, t, ev(V, twice(d), t), ev(B, d, cv(t)), profile),
         u.read_eq(ev(U, e, t), dig(A, i), select(row)),
         u.read_eq(ev(T, deg, t), ev(C, d, cv(t)), last_), update(u, v))
    col = u.finish(give(slice_(suc(i), Y), N, ln, pair(matches, along)))
    return s.finish(give(claim(suc(i)), Y, ly, columns(col)))


def matrix():
    full = inst(prefix_induction(i, suc(d), claim, start, step), suc(d), at(D.gt, suc(d)))
    s = context()
    T, lt, pr = s.take(full, K)
    u = s.branch()
    C, lc, out = u.take(select(pr), K)
    all_, eq = split(out)
    l = through(j, d)
    pts = S.close([(j, suc(d))], use(proj(inst(all_, j, l), 0), l))
    body = Bex(G, K, AND(fits(G, d, A, j), at_curve(T, G)))
    ps = columns(u.finish(give(body, C, lc, pair(pts, eq))))
    result = Bex(X, K, for_columns(Bex(G, K, AND(fits(G, d, A, j), at_curve(X, G)))))
    return close_matrix(s.finish(give(result, T, lt, ps)))


if __name__ == '__main__':
    import sys
    load_matrix(sys.argv[1])
    W.finish(S.theorem(pair(E0.prev, matrix())))
