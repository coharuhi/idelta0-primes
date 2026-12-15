"""One row with an exceptional diagonal entry. Keep its exact contribution."""
from collect import *
import collect as C
from halves import neq


def init0(path):
    setup(path)
    global j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full, f, g, i, a, b, l, r, p, s, d, y, fee
    j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full = C.j, C.x, C.v, C.w, C.Z, C.O, C.fr, C.h, C.B, C.U, C.m, C.args, C.room, C.q, C.c, C.small, C.full
    f, g = array(46, []), array(47, [])
    i, a, b, l, r, p, s, d, y, fee = vv(3800, 10)
    S.i, S.t = vv(3810, 2)


def premise():
    return every([(j, q), (v, small), (w, small)], [-EQ(j, i), f(j, v), g(j, w)], LE(v, add(w, fee)))


def prove():
    fs = [f, g]
    rows = [rowfacts(fn, *map(hyp, single(fn))) for fn in fs]
    li = hyp(LT(i, q))
    estimate = hyp(premise())
    A0, B0 = hyp(f(i, a)), hyp(g(i, b))
    la, lb, ll, lr = [hyp(LT(x, u)) for x, u in [(a, small), (b, small), (l, full), (r, full)]]

    def goal(t, p, s):
        return AND(IF(LE(t, i), LE(p, add(s, mul(t, fee)))),
                   IF(LT(i, t), LE(add(p, b), add(add(s, a), mul(t, fee)))))

    def claim(t):
        return IF(LE(t, q), every([(l, full), (r, full)], [scan(f, t, l), scan(g, t, r)], goal(t, l, r)))

    def statements(t):
        return [scan(f, t, l), scan(g, t, r)]
    at0 = [use(inst(row[4], t, lt), hyp(scan(fn, Z, t))) for row, fn, t, lt in zip(rows, fs, [l, r], [ll, lr])]
    trivial = P.adjust(pa(15, Z), Z, add(Z, mul(Z, fee)))
    empty = absurd(hyp(LT(i, Z)), pa(5, i), LE(add(Z, b), add(add(Z, a), mul(Z, fee))))
    start = pair(intro(LE(Z, i), trivial), intro(LT(i, Z), empty))
    given = bring(lambda xs: goal(Z, *xs), list(map(flip, at0)), [Z, Z], start)
    base = intro(LE(Z, q), intro_all([(l, full), (r, full)], intros(statements(Z), given)))
    lt = hyp(LE(suc(j), q))
    lj = lt_le(at(D.gt, j), lt)
    previous = use(hyp(claim(j)), weak_lt(lj))

    def advance(lp, ls, ld, ly, first, second, atf, atg):
        old = apply(many(previous, (p, lp), (s, ls)), first, second)
        raw = many(estimate, (j, lj), (d, ld), (y, ly))
        E = mul(suc(j), fee)
        lhs, rhs = add(p, d), add(s, y)

        def charge(pr):
            return apply(raw, pr, atf, atg)
        low = hyp(LE(suc(j), i))
        before = lt_le(at(D.gt, j), low)
        under = P.adjust(P.plus(use(proj(old, 0), weak_lt(before)), charge(neq(before))), lhs, add(rhs, E))
        later = hyp(LT(i, suc(j)))

        def after(le):
            return P.adjust(P.plus(use(proj(old, 1), le), charge(neflip(neq(le)))), add(lhs, b), add(add(rhs, a), E))

        def here(eq):
            def align(fn, row, pr, la, t, lx, x, hit):
                hit = rw(flip(eq), lambda p: fn(p, x), hit)
                return apply(many(row[1], (i, li), (x, lx), (t, la)), hit, pr)
            eq0 = align(f, rows[0], A0, la, a, ld, d, atf)
            eq1 = align(g, rows[1], B0, lb, b, ly, y, atg)
            bound = use(proj(old, 0), same_le(flip(eq)))
            extra = P.plus(bound, same_le(eq0), same_le(flip(eq1)), pa(5, fee))
            return P.adjust(extra, add(lhs, b), add(add(rhs, a), E))
        post = cases(use(at(D.last, i, j), later), after(hyp(LT(i, j))), here(hyp(EQ(i, j))))
        current = pair(intro(low.f, under), intro(later.f, post))
        e0 = apply(many(rows[0][5], (j, lj), (l, ll), (p, lp), (d, ld)), hyp(scan(f, suc(j), l)), first, atf)
        e1 = apply(many(rows[1][5], (j, lj), (r, lr), (s, ls), (y, ly)), hyp(scan(g, suc(j), r)), second, atg)
        return bring(lambda xs: goal(suc(j), *xs), [flip(e0), flip(e1)], [lhs, rhs], current)
    calls = [(p, at(rows[0][2], j)), (s, at(rows[1][2], j)), (d, inst(rows[0][0], j, lj)), (y, inst(rows[1][0], j, lj))]

    def useall(index, lts, vals):
        if index == 4:
            return advance(*lts, *vals)
        t, ex = calls[index]
        return get(ex, t, lambda lt, val: useall(index + 1, [*lts, lt], [*vals, val]))
    step = intro(lt.f, intro_all([(l, full), (r, full)], intros(statements(suc(j)), useall(0, [], []))))
    result = use(at(induction(j, claim(j), base, step), q), pa(15, q))
    final = use(proj(apply(many(result, (l, ll), (r, lr)), *map(hyp, statements(q))), 1), li)
    conclusion = intro_all([(l, full), (r, full), (a, small), (b, small)], intros([*statements(q), A0.f, B0.f], final))
    parts = [pr for row in rows for pr in [at(row[2], q), at(row[3], q)]]
    return gens([*args, i, fee], intros([*fr, li.f, *single(f), *single(g), estimate.f], pack(*parts, conclusion)))


if __name__ == '__main__':
    init0(sys.argv[1])
    W.finish(prove())
