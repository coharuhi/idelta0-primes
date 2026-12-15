"""Reindex exact sums by a fixed number of lanes. Include four exceptional slots when requested."""
from mixed_sum import *
import mixed_sum as MS


@contextmanager
def length(N):
    before = S.q, S.room
    try:
        S.q, S.room = N, mul(N, S.c)
        yield
    finally:
        S.q, S.room = before


def boot(path):
    prepare(path)
    global j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full, two
    j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full = C.j, C.x, C.v, C.w, C.Z, C.O, C.fr, C.h, C.B, C.U, C.m, C.args, C.room, C.q, C.c, C.small, C.full
    two = twice(O)


def num(k):
    t = Z
    for _ in range(k):
        t = suc(t)
    return t


def total(items):
    items = list(items)
    if not items:
        return Z
    result = items[0]
    for v in items[1:]:
        result = add(result, v)
    return result


def cursor(t, m):
    if m == 2:
        return twice(add(t, two))
    return twice(twice(t))


def location(t, m, i):
    if m == 2:
        return add(twice(add(t, two)), O if i else Z)
    return add(twice(add(twice(t), O if i // 2 else Z)), O if i % 2 else Z)


def choose_all(inputs, action):
    def run(i, ls, fs):
        if i == len(inputs):
            return action(ls, fs)
        t, p = inputs[i]
        return get(p, t, lambda lt, val: run(i + 1, ls + [lt], fs + [val]))
    return run(0, [], [])


def proof(m):
    off = 4 if m == 2 else 0
    N = cursor(q, m)
    large = suc(mul(N, c))
    guards = [*fr, LE(N, D.data(hyp(fr[-1]))[0])]
    f = array(54, [])
    gs = [array(55 + i, []) for i in range(m)]
    with length(N):
        base = single(f)
        wide = [*map(hyp, base), *prefix(f, list(map(hyp, [*fr[:7], guards[-1]])), *map(hyp, base))]

    def tally(t, r):
        with length(N):
            return scan(f, t, r)
    rows = [rowfacts(g, *map(hyp, single(g))) for g in gs]
    link = [every([(j, q), (v, small), (w, small)], [f(location(j, m, i), v), g(j, w)], EQ(v, w)) for i, g in enumerate(gs)]

    def combine(whole, totals):
        return EQ(whole, total(totals))
    a = V(978)
    combined = vv(980, m)
    boundary = vv(984, off)
    final = [(a, large), *bounds(combined, full), *bounds(boundary, small)]
    lits = [hyp(LT(x, u)) for x, u in final]

    def data(t):
        return [tally(cursor(t, m), a), *[scan(g, t, v) for g, v in zip(gs, combined)], *[f(num(i), v) for i, v in enumerate(boundary)]]

    def invariant(t):
        return IF(LE(t, q), every(final, data(t), combine(a, boundary + combined)))

    def previous(t):
        return [(t, large), *bounds(vv(990, m), full)]

    def advance(i, start, ls, incoming, items):
        # Extend a single flattened prefix by the m (or four boundary) values.
        # incoming proves the sum at the starting index. items consists of the value proofs.
        dist = len(items)
        end = cursor(i, m)
        endle = ls

        def step(t):
            return add(start, num(t))

        def go(k, val, lv, pr, acc):
            if k == dist:
                known = rw(P.identity_eq(step(k), end), lambda t: tally(t, val), pr)
                eq = apply(many(at(wide[3], end), (a, lits[0]), (val, lv)), hyp(tally(end, a)), known)
                return trans(eq, acc)
            entry, le, actual, pos = items[k]
            pos0 = P.identity_eq(pos, step(k))
            f0 = rw(pos0, lambda t: f(t, entry), actual)
            bound = P.adjust(D.in_sum(suc(step(k)), num(dist - k - 1)), suc(step(k)), end)
            lt = lt_le(at(D.gt, step(k)), le_le(bound, endle))

            def take(lv1, h1):
                call = many(wide[5], (step(k), lt), (V(1005 + k), lv1), (val, lv), (entry, le))
                hit = apply(call, h1, pr, f0)
                eq = trans(hit, lift(acc, lambda x: add(x, entry)))
                new = rw(P.identity_eq(suc(step(k)), step(k + 1)), lambda t: tally(t, V(1005 + k)), h1)
                return go(k + 1, V(1005 + k), lv1, new, eq)
            return get(at(wide[2], suc(step(k))), V(1005 + k), take)
        init0, li0, g0, eq0 = incoming
        g0 = rw(P.identity_eq(start, step(0)), lambda t: tally(t, init0), g0)
        return go(0, init0, li0, g0, eq0)
    P0 = V(1000)

    def base0(l0, val0):
        eq0 = use(inst(wide[4], P0, l0), val0)
        old = [(s, l, hyp(g), num(i)) for i, (s, l, g) in enumerate(zip(boundary, lits[1 + m:], data(Z)[1 + m:]))]
        zero_le = pa(5, q)
        lower = P.adjust(P.plus(*([zero_le] * m), pa(15, num(off))), cursor(Z, m), N)
        big = advance(Z, Z, lower, (P0, l0, val0, eq0), old)
        eqs = [use(inst(row[4], v, lt), hyp(g)) for v, lt, g, row in zip(combined, lits[1:], data(Z)[1:], rows)]
        result = trans(big, P.identity_eq(D.data(big)[1], total(boundary + [Z] * m)))
        return bring(lambda vs: combine(a, boundary + vs), list(map(flip, eqs)), [Z] * m, result)
    begin0 = get(at(wide[2], Z), P0, base0)
    init0 = intro(LE(Z, q), intro_all(final, intros(data(Z), begin0)))
    long = hyp(LE(suc(j), q))
    lj = lt_le(at(D.gt, j), long)
    old = use(hyp(invariant(j)), weak_lt(lj))
    before = vv(990, m)
    cells = vv(1010, m)
    new = vv(1015, m)

    def endterm(i):
        pos = location(j, m, i)
        lower = P.adjust(D.in_sum(suc(pos), num(m - i - 1)), suc(pos), cursor(suc(j), m))
        more = P.adjust(P.plus(*([long] * m), pa(15, num(off))), cursor(suc(j), m), N)
        return lt_le(at(D.gt, pos), le_le(lower, more))
    prepared = [(P0, at(wide[2], cursor(j, m))), *[(r, at(row[2], j)) for r, row in zip(before, rows)],
               *[(v, inst(wide[0], location(j, m, i), endterm(i))) for i, v in enumerate(cells)],
               *[(v, inst(row[0], j, lj)) for v, row in zip(new, rows)]]

    def update(ls, ps):
        prior = apply(many(old, *zip([P0] + before, ls[:1 + m]), *zip(boundary, lits[1 + m:])),
                    *ps[:1 + m], *map(hyp, data(j)[1 + m:]))
        values = [(r, ls[1 + m + i], ps[1 + m + i], location(j, m, i)) for i, r in enumerate(cells)]
        more = P.adjust(P.plus(*([long] * m), pa(15, num(off))), cursor(suc(j), m), N)
        big = advance(suc(j), cursor(j, m), more, (P0, ls[0], ps[0], prior), values)
        eqs = []
        for i, row in enumerate(rows):
            l1, p1 = ls[1 + m + i], ps[1 + m + i]
            l2, p2 = ls[1 + 2 * m + i], ps[1 + 2 * m + i]
            final0 = apply(many(hyp(link[i]), (j, lj), (cells[i], l1), (new[i], l2)), p1, p2)
            step = many(row[5], (j, lj), (combined[i], lits[1 + i]), (before[i], ls[1 + i]), (new[i], l2))
            eq = apply(step, hyp(data(suc(j))[1 + i]), ps[1 + i], p2)
            eqs.append(trans(lift(final0, lambda x: add(before[i], x)), flip(eq)))
        totals = [add(l, r) for l, r in zip(before, cells)]
        raw = trans(big, P.identity_eq(D.data(big)[1], total(boundary + totals)))
        return bring(lambda vs: combine(a, boundary + vs), eqs, totals, raw)
    step = intro(long.f, intro_all(final, intros(data(suc(j)), choose_all(prepared, update))))
    result = use(at(induction(j, invariant(j), init0, step), q), pa(15, q))
    hs = [*guards, *base, *[f for g in gs for f in single(g)], *link]
    outputs = [at(col[i], bound) for col, bound in [(wide, N), *[(r, q) for r in rows]] for i in [2, 3]]
    return hs, pack(*outputs, result)


def prove():
    groups = [proof(i) for i in (2, 4)]
    return gens(args, pair(*[intros(hs, p) for hs, p in groups]))


if __name__ == '__main__':
    boot(sys.argv[1])
    W.finish(prove())
