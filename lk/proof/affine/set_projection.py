"""Use forests of actual hit predicates for all three families and the final label bound."""
from from_leaves import *
import from_leaves as FL, prefix_ineq as PI, counts as CT, subtotals as ST


def init_set(path):
    launch(path)
    for name in 'Z O N A g t k v w x y u r l a h b z T c G eq adj derive frm guard cap room limit slots M total dm pm pn prod dtot ptot K C d B H ceil q j s f i vals R0 index slim frame m J Q height0 rankhs charge'.split():
        globals()[name] = getattr(FL, name)


def column(src, a, t, k, v):
    return literal(199, [*src, a, t, k], v)


def row(src, t, k):
    return lambda a, v: column(src, a, t, k, v)


def hits(z):
    return lambda c, x: literal(200, [c, x, z], Z)


def per_vertex(z):
    def edit(t, v):
        tag, args = PN.locate(t)
        if tag in (200, 201, 202) and v == Z and len(args) == {200: 2, 201: 1, 202: 3}[tag]:
            return literal(tag, [*args, z], Z)
        return R(t, v)
    return edit


def pred(q, src, a, k):
    kind, c, j = src
    test = (PI.prefix(q, c) if kind == Z else PI.filtered(c, j) if kind == O else PI.independent(c, j))
    return PN.changegraph(test(a), per_vertex(k))


def cols(src):
    def col(a):
        return lambda t, k, v: column(src, a, t, k, v)
    return Ball(a, K, conj(*typed(col(a), M, A, g), leaves(col(a), M, A, lambda k: pred(q, src, a, k))))


def forests():
    return [Ball(c, suc(q), cols(U(c))), every([(c, q), (j, suc(c))], [], cols(F(c, j))), every([(c, q), (j, c)], [], cols(I(c, j)))]


def use_sum(K, A):
    def edit(t, v):
        tag, args = PN.locate(t)
        if tag == 198 and len(args) == 5:
            return weights(K, A, row(args[:3], *args[3:]), v)
        return R(t, v)
    return edit


def top_bound():
    a0, t0 = vv(3402, 2)
    return every([(a0, K), (t0, cap)], [column(U(q), a0, M, Z, t0)], LE(value(t0), T))


def apply_count(q0, src):
    def edit(t, v):
        tag, args = PN.locate(t)
        if tag == 182 and len(args) == 3:
            return column(src, *args, v)
        if tag == 183 and len(args) == 2 and v == Z:
            return pred(q0, src, *args)
        return R(t, v)
    return at(expand.copy('count_tree', edit, lambda x: 1648 if x == 1316 else x), *frm, K, M, A, g)


def prove():
    M0, c0, j0, e0, k0, A0 = vv(1630, 6)
    short = LE(K, AC.high)
    ctr = CT.guards[-1]
    small = [*guard[:-1], short, ctr]

    def run(src):
        p = apply(apply_count(M0, src), *map(hyp, small))
        return at(gens([M0, c0, j0], p), q, c, j)
    cases0 = list(map(hyp, forests()))
    ind = [[(c, suc(q))], [(c, q), (j, suc(c))], [(c, q), (j, c)]]
    sources = [U(c0), F(c0, j0), I(c0, j0)]
    all0 = []
    for src, bs, hyp0 in zip(sources, ind, cases0):
        data = many(hyp0, *[(v, hyp(LT(v, b))) for v, b in bs])
        full, entry = split(use(run(src), data))
        all0.append((intro_all(bs, full), intro_all(bs, entry)))
    transfer = use_sum(K, A)
    assert [x.f for x, y in all0] == [PN.changegraph(test, transfer) for test in families()]
    print('trees', W.proofs, flush=True)
    expect = [Ball(k, M, PN.changegraph(p, per_vertex(k))) for p in [PI.covered(K, q), PI.joint_bound(K, q)]]
    lk = hyp(LT(k, M))
    count = at(gen(k0, at(expand.copy('prefix_ineq', per_vertex(k0)), *frm, K, q)), k)
    initial, loss, merge = split(apply(count, *map(hyp, CT.guards), hyp(short), *[inst(hyp(p), k, lk) for p in expect]), 3)
    lc, lj = hyp(LT(c, q)), hyp(LT(j, c))

    def U0(c, lc):
        return U(c), inst(all0[0][1], c, lc)

    def F0(j, lj):
        return F(c, j), many(all0[1][1], (c, lc), (j, lj))

    def I0():
        return I(c, j), many(all0[2][1], (c, lc), (j, lj))

    def compare(index, entries, order, raw, goal):
        vs = [v for (v, a) in entries]
        marks = [weights(K, A, row(src, O, k), v) for v, (src, h) in entries]

        def recur(old):
            idx = len(old)
            if idx < len(entries):
                v, (src, h) = entries[idx]
                known = use(many(h, (k, lk), (v, hyp(LT(v, ceil)))), hyp(marks[idx]))
                return get(known, V(1640 + idx), lambda lu, data: recur(old + [(V(1640 + idx), lu, *split(data))]))
            pr = apply(many(raw, *[(old[i][0], old[i][1]) for i in order]), *[old[i][2] for i in order])
            eqs = [o[3] for o in old]
            qcost = [P.scale(A, pr)]
            if len(entries) == 2:
                cc = [same_le(eqs[0]), same_le(flip(eqs[1]))]
            elif order == [0, 1, 2]:
                cc = [same_le(eqs[0]), same_le(flip(eqs[1])), P.scale(q, same_le(flip(eqs[2])))]
            else:
                cc = [same_le(eqs[0]), same_le(flip(eqs[1])), same_le(eqs[2])]
            return derive(*reversed(D.data(hyp(goal))), *qcost, *cc)
        return intro_all([*index, (k, M), *[(v, ceil) for v in vs]], intros(marks, recur([])))
    tests = [compare([(c, q)], [(f, F0(Z, at(D.zgt, c))), (u, U0(q, at(D.gt, q)))], [0, 1], inst(initial, c, lc), LE(f, u)),
        compare([(c, q), (j, c)], [(f, F0(j, D.bounded_succ(weak_lt(lj)))), (h, F0(suc(j), D.bounded_succ(D.discard(j, c, lj)))), (i, I0())],
                [0, 1, 2], many(loss, (c, lc), (j, lj)), LE(f, add(h, mul(q, i)))),
        compare([(c, q)], [(u, U0(c, D.bounded_succ(weak_lt(lc)))), (w, U0(suc(c), D.bounded_succ(D.discard(c, q, lc)))), (f, F0(c, at(D.gt, c)))],
                [0, 2, 1], inst(merge, c, lc), LE(add(u, f), w))]
    assert [p.f for p in tests] == [PN.changegraph(f, transfer) for f in leaf_rules()]
    print('comparisons', W.proofs, flush=True)
    labels = inst(cases0[0], q, at(D.gt, q))
    a0, x0, v0, w0 = vv(3402, 4)
    l0 = hyp(LT(a0, K))
    av, one, _, _ = split(inst(labels, a0, l0), 4)
    fits = adj(pa(15, M), mul(M, suc(Z)), M)
    greater = at_node(av, M, at(D.gt, M), Z, pm, dm, fits)
    arr = row(U(q), M, Z)
    have = get(greater, x0, lambda lx, data: give(Bex(x0, cap, arr(a0, x0)), x0, lx, data))
    terms = [(a0, K), (v0, cap), (w0, cap)]
    same = apply(many(one, (M, at(D.gt, M)), (Z, pm), *[(a, hyp(LT(a, b))) for a, b in terms[1:]]), dm, fits)
    supply = pair(intro_all([(a0, K)], have), intro_all(terms, same))

    def change(t, v):
        tag, args = PN.locate(t)
        if tag == 170 and len(args) == 1:
            return column(U(M0), args[0], e0, Z, v)
        return R(t, v)
    subtotal = at(gens([M0, e0], at(expand.copy('subtotals', change), *frm, K, A, C, T)), q, M)
    _, rule = split(apply(subtotal, *map(hyp, [*guard[:-1], short]), *split(supply), hyp(top_bound())))
    top = intro_all([(u, ceil)], inst(rule, u, hyp(LT(u, ceil))))
    assert top.f == PN.changegraph(subst(top_goal()), transfer)
    print('top', W.proofs, flush=True)
    whole = conj(*typed(root, total, A, g))
    main = at(gens([k0, A0], at(expand.copy('from_leaves', use_sum(k0, A0)), *vals, m, J, Q)), K, A)
    pre = [*frame, whole, *rankhs, LE(M, mul(floor_size(q), Q)), charge]
    extra = [PN.changegraph(subst(x), transfer) for x in [marginal(), intersection_test()]]
    answer = apply(main, *map(hyp, pre), *[p for p, _ in all0], *tests, top, *map(hyp, extra))
    return gens([*vals, m, J, Q], intros([*pre, short, ctr, *forests(), *expect, top_bound(), *extra], answer))


if __name__ == '__main__':
    init_set(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
