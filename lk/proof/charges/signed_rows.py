"""Construct all sixteen lane, diagonal and boundary readings from one approximate tree."""
from tree_data import *


def prove():
    x, u, c, e, root, y = vv(2310, 6)
    n = row(x)
    cap = suc(c)
    hs = cube_hs(x, u, c, e, root)
    *given, space = map(hyp, hs)
    fr = given[-8:]
    host = law(previous('martingale'), *frame(), n, u, c, e, root, *given)
    structure, series = split(host)
    original, exists, one, odd, stable, local = split(structure, 6)
    all0, one0, _, top, leaf, _ = split(original, 6)
    ly = hyp(LT(y, u))
    sums0 = split(inst(series, y, ly), 3)
    f = components(u, y)
    j = V(3402)
    a, v, w = vv(3403, 3)
    lj = hyp(LT(j, n))

    def pair_at(i, lt):
        return many(exists, (i, lt), (y, ly))

    def only_at(i, lt):
        return many(one, (i, lt), (y, ly))

    def side(b):
        g = channel_of(f, b)
        p, q = vv(2316, 2)

        def select(lp, lq, data):
            return give(Bex(a, cap, g(j, a)), [p, q][b], [lp, lq][b], proj(data, b))
        full = intro_all([(j, n)], wrap_ex(pair_at(j, lj), [p, q], select))
        lv, lw = hyp(LT(v, cap)), hyp(LT(w, cap))
        vals = [hyp(g(j, i)) for i in (v, w)]

        def agree(lp, lq, data):
            def extend(t):
                return pair(proj(data, 0), t) if b else pair(t, proj(data, 1))
            idx = [(p, lp), (v, lv), (p, lp), (w, lw)] if b else [(v, lv), (q, lq), (w, lw), (q, lq)]
            return proj(apply(many(only_at(j, lj), *idx), *map(extend, vals)), b)
        same = intro_all([(j, n), (v, cap), (w, cap)], intros([t.f for t in vals], wrap_ex(pair_at(j, lj), [p, q], agree)))
        source = expand.copy('array_lanes', g)
        result = law(source, *frame(), x, c, *fr, full, same)
        return split(result, 7)
    sides = [side(b) for b in range(2)]
    print('both signs', W.total_lines, flush=True)

    def squares(i):
        def replace(t, v):
            tag, args = locate(t)
            if tag == 232 and len(args) == 2:
                return f(index(args[0], i), args[1], v)
            return R(t, v)
        k, p, q, r, s = vv(2304, 5)
        lk = hyp(LT(k, x))
        lt = small_pos(x, k, lk, i)
        pos = index(k, i)

        def take(lp, lq, data):
            return witness(nested(ran([p, q], cap), f(pos, p, q)), p, lp, q, lq, data)
        full = intro_all([(k, x)], wrap_ex(pair_at(pos, lt), [p, q], take))
        idx = ran([p, q, r, s], cap)
        single = intro_all([(k, x), *idx], many(only_at(pos, lt), *slots0(idx)))
        args = [*fr[:6], space, le_le(short_rows(x), fr[7])]
        result = law(expand.copy('row_diagonals', replace), *frame(), x, c, *args, full, single)
        return split(result, 4)
    sqs = [squares(i) for i in range(2)]
    by_lane = [sides[b][2 + 2 * i:4 + 2 * i] for i in range(2) for b in range(2)]
    records = [*by_lane, *[row[2 * b:2 * b + 2] for row in sqs for b in range(2)]]
    first = [small_head(x, i) for i in range(4)]
    vs = vv(2320, 16)
    more = vv(2360, 16)
    idx, idx2 = sizes(x, c, vs), sizes(x, c, more)

    def data(vals):
        return conj(*readings(x, c, f, vals))

    def finish(ls, fs):
        def step(i, ls, fs):
            if i == 4:
                p = pack(*fs)
                assert p.f == data(vs)
                return join_ex(idx, p, *ls)
            return wrap_ex(pair_at(num(i), first[i]), vs[8 + 2 * i:10 + 2 * i],
                           lambda lp, lq, g: step(i + 1, ls + [lp, lq], fs + [g]))
        return step(0, ls, fs)
    full = choose_all([(v, g[0]) for v, g in zip(vs, records)], finish)
    print('all values', W.total_lines, flush=True)
    before, after = map(hyp, [data(vs), data(more)])
    lo, hi = slots0(idx), slots0(idx2)
    left0, right0 = split(before, 12), split(after, 12)
    equal = [apply(many(g[1], lo[i], hi[i]), left0[i], right0[i]) for i, g in enumerate(records)]
    for i in range(4):
        k = 8 + 2 * i
        rule = many(only_at(num(i), first[i]), *lo[k:k + 2], *hi[k:k + 2])
        equal.extend(split(apply(rule, left0[8 + i], right0[8 + i])))
    unique = intro_all([*idx, *idx2], intros([before.f, after.f], pack(*equal)))
    # Reassemble the two sums exactly in boundary-first order and then apply the telescope.
    value, b, p, q = vv(2380, 4)
    lv = hyp(LT(value, cap))
    bottom = hyp(entry(W.Z, y, value))
    start0 = use(proj(many(leaf, (y, ly), (value, lv)), 1), bottom)
    ln = at(D.gt, n)

    def estimate(lb, lp, lq, end, pos, neg):
        root_eq = use(many(top, (y, ly), (b, lb)), end)
        final = apply(many(law(sums0[2], n, pa(15, n)), (value, lv), (b, lb), (p, lp), (q, lq)), start0, end, pos, neg)
        equations = []
        for i, rec in enumerate(sides):
            bounds = [[(p, lp), (q, lq)][i], lo[i], lo[2 + i], *lo[8 + i::2]]
            rows = [[pos, neg][i], left0[i], left0[2 + i], *[proj(h, i) for h in left0[8:]]]
            proof = apply(many(rec[-1], *bounds), *rows)
            assert proof.f == EQ([p, q][i], grouped(vs, i))
            equations.append(proof)
        targets = residual(vs, twice(value), twice(root), twice(mul(n, e)))

        def rewrite(g, target):
            for t, pr in zip([b, p, q], [root_eq, *equations]):
                old = g.f
                g = rw(pr, lambda a: W.sub(old, t, a), g)
            r, l = D.data(hyp(target))
            return P.adjust(g, l, r)
        return pair(*(rewrite(g, t) for g, t in zip(split(final), targets)))
    conclusion = choose_all([(b, many(all0, (n, ln), (y, ly))), (p, sides[0][0]), (q, sides[1][0])],
                          lambda ls, fs: estimate(*ls, *fs))
    check = intro_all([(value, cap), *idx], intros([bottom.f, before.f], conclusion))
    result = pack(exists, one, odd, stable, intro_all([(y, u)], pack(full, unique, check)))
    return gens([*frame(), x, u, c, e, root], intros(hs, result))


if __name__ == '__main__':
    run(prove)
