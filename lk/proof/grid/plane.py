"""A rectangular table of values defines one field-valued function.
Rows are R(j,D), j <= d < q. The field diagrams use R(q,...).
"""
from tabulate import *


def load_plane(path, source='tabulate'):
    global h, q, K, Z, O, cap, d, e, idx, col, D0, D1, P0, A0, G0, G1, z, x, unit, dc, ec, dq, eq_, data
    load_tab(path, source)
    h, q, K, Z, O, cap = AP.h, AP.q, AP.K, W.Z, W.O, AP.cap
    d, e, idx, col, D0, D1, P0, A0, G0, G1, z, x = vv(2050, 12)
    dc, ec = carg(d)[1], carg(e)[1]
    dq, eq_ = qarg(d)[1], qarg(e)[1]
    unit = V(2040)
    data = hyp(input_())


def input_():
    total = Bex(D0, K, R(idx, D0))
    single = Ball(D0, K, Ball(D1, K, chain(R(idx, D0), R(idx, D1), EQ(D0, D1))))
    return Ball(idx, suc(d), AND(total, single))


def cell(z):
    def f(j, v):
        return Ball(D0, K, Ball(P0, K, chain(R(j, D0), fits(P0, e, D0, col), eqn(ev(P0, e, z), v))))
    return Predicate('row_value', 2, f, [*E0.ctx, e, z])


def section(z, G):
    return Bex(A0, K, AND(table(cell(z), A0, d), fits(G, d, A0, idx)))


def close_plane(pr):
    return S.close([(d, cap), (e, cap)], pr, [dq.f, eq_.f, data.f])


def interpolate_on(s, A, k, lk, lq, idx):
    ex = inst(use(inst(E0.pieces['interpolate'], k, lk), lq), *s_arg(s, A, K))
    P, lp, rows = s.take(ex, K)
    return P, lp, rebind(rows, (idx, suc(k)))


def agree_on(s, H, J, k, lk, lq, idx, one, two):
    # Both polynomials interpolate the same word.
    i = V(1989)
    l = through(i, k)
    u = s.branch(restrict(i, k, l, lq), restrict(i, k, l, lk))
    A, a, b = idx, one, two
    v = dig(A, i)
    first_ = u.read_eq(ev(H, k, i), v, inst(a, i, l))
    second = u.read_eq(ev(J, k, i), v, inst(b, i, l))
    eq = u.write(ev(H, k, i), ev(J, k, i), trans(first_, flip(second)))
    known = S.close([(i, suc(k))], u.finish(eq))
    rule = use(inst(E0.pieces['determined'], k, lk), lq)
    return use(many(rule, s_arg(s, H, K), s_arg(s, J, K)), known)


def choose_row(s, j, l):
    exists, single = split(inst(data, j, l))
    D_, ld, r = s.take(exists, K)
    P, lp, fit = interpolate_on(s, D_, e, ec, eq_, col)
    return D_, ld, r, P, lp, fit, single


def exists():
    j = unit
    s = scope(ec)
    F = cell(z)
    D_, ld, r, P, lp, fit, single = choose_row(s, j, through(j, d))
    val, lv = s.arg(ev(P, e, z))
    same = apply(many(single, karg(D0), (D_, ld)), hyp(R(j, D0)), r)
    moved = rw(same, lambda w: fits(P0, e, w, col), hyp(fits(P0, e, D0, col)))
    agrees = agree_on(s, P0, P, e, ec, eq_, D_, moved, fit)
    v = s.branch()
    value = point_read(v, z, ev(P0, e, z), ev(P, e, z), agrees)
    row = S.close([(D0, K), (P0, K)], v.finish(v.write(ev(P0, e, z), val, value)), [R(j, D0), fits(P0, e, D0, col)])
    supply = S.close([(j, suc(d))], s.finish(give(answers(F, j), val, lv, row)))
    u = scope(dc)
    A, la, tab = u.take(pack_choices(d, dc, F, supply), K)
    G, lg, fit = interpolate_on(u, A, d, dc, dq, idx)
    sec = give(section(z, G), A, la, pair(tab, fit))
    result = give(Bex(G0, K, section(z, G0)), G, lg, sec)
    return S.close([(z, q)], u.finish(result))


def read_column(s, z, A, tab, j, l, D_, r, P, fit):
    v, lv, ent = s.take(inst(tab, j, l), q)
    read_, rule = split(ent)
    value = apply(many(rule, s_arg(s, D_, K), s_arg(s, P, K)), r, fit)
    return trans(s.read_eq(ev(P, e, z), v, value), flip(s.recognize(dig(A, j), v, lv, read_)))


def read_section(s, z, G, source, j, l, D_, r, P, fit):
    A, la, part_ = s.take(source, K)
    tab, grid_ = split(part_)
    one = s.read_eq(ev(G, d, j), dig(A, j), inst(grid_, j, l))
    two = read_column(s, z, A, tab, j, l, D_, r, P, fit)
    return trans(one, flip(two))


def unique():
    i = V(1989)
    l = through(i, d)
    s = scope(dc, ec, restrict(i, d, l, dq), restrict(i, d, l, dc))
    D_, ld, r, P, lp, fit, _ = choose_row(s, i, l)

    def value(G):
        return read_section(s, z, G, hyp(section(z, G)), i, l, D_, r, P, fit)
    same = s.write(ev(G0, d, i), ev(G1, d, i), trans(value(G0), flip(value(G1))))
    all_ = S.close([(i, suc(d))], s.finish(same))
    eq = use(inst(E0.pieces['determined'], d, dc), dq)
    everywhere = use(many(eq, karg(G0), karg(G1)), all_)
    return S.close([(z, q), (G0, K), (G1, K)], rebind(everywhere, (x, q)), [section(z, G0), section(z, G1)])


def original():
    i, j = V(2062), V(2063)
    l, r = through(i, e), through(j, d)
    s = scope(dc, ec, restrict(j, d, r, dq), restrict(j, d, r, dc), restrict(i, e, l, eq_), restrict(i, e, l, ec))
    P, lp, fit = interpolate_on(s, D0, e, ec, eq_, col)
    value = read_section(s, i, G0, hyp(section(i, G0)), j, r, D0, hyp(R(j, D0)), P, fit)
    hit = s.read_eq(ev(P, e, i), dig(D0, i), inst(fit, i, l))
    out = s.write(ev(G0, d, j), dig(D0, i), trans(value, hit))
    return S.close([(j, suc(d)), (i, suc(e)), (D0, K), (G0, K)], s.finish(out), [R(j, D0), section(i, G0)])


if __name__ == '__main__':
    import sys
    load_plane(sys.argv[1])
    W.finish(S.theorem(pair(E0.prev, close_plane(pack(exists(), unique(), original())))))
