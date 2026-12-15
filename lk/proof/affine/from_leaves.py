"""The three projection comparisons follow from leaf inequalities on prefix, filtered and pair counts."""
from filtered import *
import filtered as FI
from four_way import side, fee


def launch(path):
    warm0(path)
    for name in 'Z O N A g t k v w x y u r l a h b z T c G eq adj derive frm guard cap room limit slots M total dm pm pn prod dtot ptot K C d B H ceil q j s f i vals R0 index slim frame'.split():
        globals()[name] = getattr(FI, name)
    global m, J, Q, height0, rankhs, charge
    m, J, Q = vv(1568, 3)
    height0 = depth(q, J)
    rankhs = base_laws(q, m, J, Q)
    charge = LE(mul(C, mul(height0, mul(add(twice(O), q), g))), d)


def U(c):
    return [Z, c, Z]


def F(c, j):
    return [O, c, j]


def I(c, j):
    return [twice(O), c, j]


def node(src, t, k, y):
    return literal(198, [*src, t, k], y)


def desc(src):
    return conj(*typed(lambda t, k, v: node(src, t, k, v), M, H, mul(K, g)))


def families():
    return [Ball(c, suc(q), desc(U(c))), every([(c, q), (j, suc(c))], [], desc(F(c, j))), every([(c, q), (j, c)], [], desc(I(c, j)))]


def leaf_rules():
    def raw(src, v):
        return node(src, O, k, v)
    return [every([(c, q), (k, M), (f, ceil), (u, ceil)], [raw(F(c, Z), f), raw(U(q), u)], LE(f, u)),
        every([(c, q), (j, c), (k, M), (f, ceil), (h, ceil), (i, ceil)], [raw(F(c, j), f), raw(F(c, suc(j)), h), raw(I(c, j), i)], LE(f, add(h, mul(q, i)))),
        every([(c, q), (k, M), (u, ceil), (w, ceil), (f, ceil)], [raw(U(c), u), raw(U(suc(c)), w), raw(F(c, c), f)], LE(add(u, f), w))]


def transform(atM):
    def edit(t, v):
        tag, args = PN.locate(t)
        if tag in (191, 192, 193) and len(args) == (1 if tag == 191 else 2):
            return node([U, F, I][tag - 191](*args), atM, Z, v)
        return R(t, v)
    return edit


def subst(form):
    return PN.changegraph(form, transform(M))


def prove():
    ids = vv(1555, 12)

    def edit(t, v):
        tag, args = PN.locate(t)
        if tag in range(194, 198) and len(args) == 2:
            a = 3 * (tag - 194)
            return node(ids[a:a + 3], *args, v)
        return R(t, v)
    basic = gens(ids, at(gen(V(1572), at(expand.copy('four_way', edit), V(1572), m, J, Q, M, H, mul(K, g))), q))
    present, pf, pi = map(hyp, families())
    raw0, raw1, raw2 = map(hyp, leaf_rules())
    lc = hyp(LT(c, q))
    lj = hyp(LT(j, c))

    def available(p, src, v):
        entry = proj(p, 0)
        ok = adj(pa(15, M), mul(M, suc(Z)), M)
        top = at_node(entry, M, at(D.gt, M), Z, pm, dm, ok)
        return get(top, v, lambda l, z: give(Bex(v, ceil, node(src, M, Z, v)), v, l, z))
    supply = [intro_all([(c, suc(q))], available(inst(present, c, hyp(LT(c, suc(q)))), U(c), u)),
        intro_all([(c, q), (j, suc(c))], available(many(pf, (c, lc), (j, hyp(LT(j, suc(c))))), F(c, j), f)),
        intro_all([(c, q), (j, c)], available(many(pi, (c, lc), (j, lj)), I(c, j), i))]
    assert [p.f for p in supply] == [subst(x) for x in supplies()]
    guards = [*rankhs, smooth.dy(M), LE(M, mul(floor_size(q), Q))]

    def compare(src, ps, coeff, raw, values, positions, out, le):
        alpha, beta = coeff
        flat = sum(src, [])
        rule = apply(at(basic, *flat, alpha, beta), *map(hyp, guards), *ps)
        body = vv(1542, 4)

        def tests(src, t, k, vs):
            return [node(d, t, k, v) for d, v in zip(src, vs)]

        def terms(vs):
            return [(x, hyp(LT(x, ceil))) for x in vs]
        args = [body[a] for a in positions]
        premises = tests(src, O, k, body)
        local = apply(many(raw, (k, hyp(LT(k, M))), *terms(args)), *[hyp(premises[a]) for a in positions])
        raw0 = adj(local, side(alpha, *body[:2]), side(beta, *body[2:]))
        at_leaf = intro_all([(k, M), *[(x, ceil) for x in body]], intros(premises, raw0))
        members = tests(src, M, Z, values)
        top = apply(many(use(rule, at_leaf), *terms(values)), *map(hyp, members))
        bound = P.scale(mul(C, mul(height0, g)), le)
        err = derive(mul(C, mul(height0, fee(alpha, beta, g))), d, bound, hyp(charge))
        v1, v2 = D.data(hyp(out))
        answer = derive(v2, v1, P.scale(C, top), P.scale(K, err))
        return intro_all([(values[a], ceil) for a in positions], intros([members[a] for a in positions], answer))

    def fil(j, lt):
        return many(pf, (c, lc), (j, lt))
    one0 = fil(Z, at(D.zgt, c))
    last = inst(present, q, at(D.gt, q))
    a, b = F(c, Z), U(q)
    small = compare([a, a, b, b], [one0, one0, last, last], [Z, Z], inst(raw0, c, lc), [f, f, u, u], [0, 2],
                  LE(value(f), add(value(u), scale(d))), adj(pa(5, q), add(Z, Z), q))

    def row0(pr):
        return intro_all([(c, q)], pr)
    small = row0(small)
    a, b, d0 = F(c, j), F(c, suc(j)), I(c, j)
    first = fil(j, lt_trans(lj, at(D.gt, c)))
    next0 = fil(suc(j), D.bounded_succ(D.discard(j, c, lj)))
    pair0 = many(pi, (c, lc), (j, lj))
    step = compare([a, a, b, d0], [first, first, next0, pair0], [Z, q], many(raw1, (c, lc), (j, lj)), [f, f, h, i], [0, 2, 3],
                  LE(value(f), add(add(value(h), mul(q, value(i))), scale(d))), adj(pa(15, q), add(Z, q), q))
    step = intro_all([(c, q), (j, c)], step)
    left = inst(present, c, lt_trans(lc, at(D.gt, q)))
    right = inst(present, suc(c), D.bounded_succ(D.discard(c, q, lc)))
    fresh = fil(c, at(D.gt, c))
    a, b, d0 = U(c), U(suc(c)), F(c, c)
    merge = compare([a, d0, b, b], [left, fresh, right, right], [O, Z], inst(raw2, c, lc), [u, f, w, w], [0, 2, 1],
                  LE(add(value(u), value(f)), add(value(w), scale(d))), adj(use(pa(7, q), pn), add(O, Z), q))
    merge = row0(merge)
    assert [p.f for p in [small, step, merge]] == [subst(x) for x in comparison_tests()]
    print('leaf transfers', W.proofs, flush=True)
    m0 = V(1571)
    final = at(gen(m0, at(expand.copy('filtered', transform(m0)), *vals)), M)
    whole = conj(*typed(root, total, A, g))
    top, mean, joint = [subst(p) for p in [top_goal(), marginal(), intersection_test()]]
    answer = apply(final, *map(hyp, [*frame, whole]), *supply, hyp(top), hyp(mean), small, step, merge, hyp(joint))
    hs = [*frame, whole, *rankhs, guards[-1], charge, *families(), *leaf_rules(), top, mean, joint]
    return gens([*vals, m, J, Q], intros(hs, answer))


if __name__ == '__main__':
    launch(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
