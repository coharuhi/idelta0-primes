"""One extra unit per row must be paid by distinct exceptional columns."""
from matrix_mass import *


def mass_tests(m, n, f=incidence, g=incidence2, c=extra):
    i, j, u, v = vv(2661, 4)
    head = every([(i, m), (u, CT.bound(n)), (v, CT.bound(n))], [row(n, f, i, u), row(n, g, i, v)], LE(suc(v), u))
    tail = every([(j, n), (u, CT.bound(m)), (v, CT.bound(m))], [col(m, f, m, j, u), col(m, g, m, j, v)],
            AND(IF(c(j), LE(u, suc(v))), IF(-c(j), LE(u, add(v, W.Z)))))
    return head, tail


def prove():
    m, n, i, j, x, y, h, s, t, u, v = vv(2665, 11)
    Z, O = W.Z, W.O
    hs = frame_mass(m, n)
    M = matrix_bound(m, n)
    guards = list(map(hyp, hs))
    head, tail = map(hyp, mass_tests(m, n))

    def edit(x, v):
        tag, args = PN.locate(x)
        if tag == 222 and len(args) == 2:
            return incidence2(*args)
        return R(x, v)

    def table(pr, f):
        raw, empty, step = split(apply(at(pr, *AC.frm, m, n), *guards), 3)

        def T(i, k, x):
            return mass(m, n, f, i, k, x)

        def exists(i, k):
            return at(proj(at(raw, i), 0), k)
        col0 = CT.Count(m, lambda r: f(r, j))

        def cell(k, lk):
            return at(gen(j, col0.exists), k, m)
        totals = (lambda k, x: T(m, k, x), *split(at(raw, m), 3))
        return T, exists, empty, step, totals, cell
    X, ex1, zero1, rise1, data1, cell1 = table(reuse.copy('matrix_mass'), incidence)
    Y, ex2, zero2, rise2, data2, cell2 = table(expand.copy('matrix_mass', edit), incidence2)
    _, _, derive = setup_normal()

    def compare(j, lj, a, la, b, lb, ha, hb, flag):
        ans = apply(many(tail, (j, lj), (a, la), (b, lb)), ha, hb)
        return use(proj(ans, 0 if flag.f == extra(j) else 1), flag)
    upper = comparison(n, M, data1, data2, extra, cell1, cell2, compare, False)
    idx = [(x, M), (y, M)]
    lx, ly = [k for _, k in slots0(idx)]

    def marks(i):
        return [X(i, n, x), Y(i, n, y)]

    def inv(i):
        return IF(LE(i, m), every(idx, marks(i), LE(add(i, y), x)))

    def wrap(i, proof):
        return intro(LE(i, m), intro_all(idx, intros(marks(i), proof)))
    ex = use(inst(zero1, x, lx), hyp(marks(Z)[0]))
    ey = use(inst(zero2, y, ly), hyp(marks(Z)[1]))
    init = wrap(Z, derive(add(Z, y), x, same_le(ey), same_le(flip(ex))))
    le = hyp(LE(suc(i), m))
    li = lt_le(at(D.gt, i), le)
    old = use(hyp(inv(i)), weak_lt(li))
    ca = CT.Count(n, lambda j: incidence(i, j))
    cb = CT.Count(n, lambda j: incidence2(i, j))

    def advance(bounds, values):
        ls, lt, lu, lv = bounds
        a, b, first, second = values
        prev = apply(many(old, (s, ls), (t, lt)), a, b)
        diff = apply(many(head, (i, li), (u, lu), (v, lv)), first, second)
        up = apply(many(rise1, (i, li), (x, lx), (s, ls), (u, lu)), hyp(marks(suc(i))[0]), a, first)
        down = apply(many(rise2, (i, li), (y, ly), (t, lt), (v, lv)), hyp(marks(suc(i))[1]), b, second)
        return derive(add(suc(i), y), x, prev, diff, same_le(flip(up)), same_le(down))
    input0 = [(s, ex1(i, n)), (t, ex2(i, n)), (u, at(ca.exists, n)), (v, at(cb.exists, n))]
    step = wrap(suc(i), choose_all(input0, advance))
    final = use(at(induction(i, inv(i), init, step), m), pa(15, m))
    lh = hyp(LT(h, CT.bound(n)))
    value = hyp(CT.scan0(n, extra, n, h))

    def finish(lx, ha, ly, hb):
        small = apply(many(upper, (x, lx), (y, ly), (h, lh)), ha, hb, value)
        big = apply(many(final, (x, lx), (y, ly)), ha, hb)
        return derive(m, h, small, big)
    result = get(ex1(m, n), x, lambda *ar: get(ex2(m, n), y, lambda *bs: finish(*ar, *bs)))
    return gens([*AC.frm, m, n], intros([*hs, head.f, tail.f], intro_all([(h, CT.bound(n))], intro(value.f, result))))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
