"""A cancelling position for each pair suffices for the global square comparison."""
from matrix_energy import *
import matrix_energy as ME, pairednodes as PN
from halves import change


def start1(path):
    boot(path)
    global j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full, cell, comp, unit, I, J, n, u, k, y, l, r, a, b, d, e, err, mask, inner, D0, V0, V1, top
    j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full = C.j, C.x, C.v, C.w, C.Z, C.O, C.fr, C.h, C.B, C.U, C.m, C.args, C.room, C.q, C.c, C.small, C.full
    comp, cell, unit, I, J = vv(800, 5)
    n, u, k, y, l, r, a, b, d = vv(3300, 9)
    j = V(838)
    e, inner = V(3490), V(3822)
    err = mul(n, twice(e))
    mask, D0, V0, V1 = vv(820, 4)
    top = suc(cell)
    PN.u, PN.Z = u, Z


def parts(i, y, a, b):
    return AND(family(0, y, i, a), family(1, y, i, b))


def parity(i, odd):
    z, t, p, s = vv(825, 4)
    bs = [(z, u), (t, u), (p, suc(comp)), (s, suc(comp))]
    return every(bs, [change(u, mask, z, t), parts(i, z, p, s)], parts(i, t, s, p) if odd else parts(i, t, p, s))


def parity_at(i, h):
    return OR(AND(parity(i, True), parity(h, False)), AND(parity(i, False), parity(h, True)))


def needed():
    return every([(j, q), (inner, q)], [-EQ(inner, j)], Bex(mask, u, parity_at(j, inner)))


def swap(dy, br, trees, base, exact, rule, rev):
    li, lj = hyp(LT(j, q)), hyp(LT(inner, q))
    ci, cj = (j, li), (inner, lj)

    def replace(t, v):
        tag, fields = locate(t)
        if tag in (23, 24) and len(fields) == 2:
            return graph((tag - 23) ^ rev)(j, inner, *fields, v)
        if v == Z:
            return EQ(t, mask)
        return R(t, v)
    trial = at(expand.copy('xorcompare', replace), n, u, top, e, v, w, Z)
    values = [split(many(trees[s], ci, cj), 4) for s in (rev, 1 - rev)]
    trial = apply(trial, dy, br, *[p for row in values for p in row[:2]])
    z, t0, t1, _, t2, t3 = vv(3365, 6)
    bs = [(y, u), (z, u), *bounds([t0, t1, t2, t3], top)]
    ly, lz, lt0, lt1, lt2, lt3 = [hyp(LT(s, b)) for s, b in bs]
    hit = hyp(change(u, mask, y, z))
    data = [hyp(graph(s)(j, inner, Z, Y0, t)) for s, Y0, t in [(rev, y, t0), (rev, z, t1), (1 - rev, y, t2), (1 - rev, z, t3)]]
    preds = [hit.f, *[p.f for p in data]]
    as0 = vv(830, 4)

    def provepoint(lts, vals):
        def case(bit):
            facts = split(hyp(W.expr[rule.f][bit + 1]))

            def move(i):
                xi, yi = as0[2 * i:2 * i + 2]
                lx, lt = lts[2 * i:2 * i + 2]
                raw = many(facts[i], (y, ly), (z, lz), (xi, lx), (yi, lt))
                return split(apply(raw, hit, pair(*vals[2 * i:2 * i + 2])))
            new = [*move(0), *move(1)]
            order = [1, 0, 2, 3] if bit == 0 else [0, 1, 3, 2]

            def atcell(pos, side, lt):
                vert, lv, order0, proofs = (z, lz, order, new) if pos % 2 else (y, ly, range(4), vals)
                first, second, third, fourth = [(as0[t], lts[t]) for t in order0]
                value = [t0, t1, t2, t3][pos]
                row = many(exact[side], (vert, lv), ci, first, second, cj, third, fourth, (value, lt))
                return apply(row, *proofs, data[pos])
            f0, f1, g0, g1 = [atcell(t, (t // 2) ^ rev, le) for t, le in enumerate((lt0, lt1, lt2, lt3))]
            eq1, eq2 = P.both(f0, f1, add), P.both(g0, g1, add)
            result = combine(eq1, P.identity_eq(D.data(eq1)[1], D.data(eq2)[1]), flip(eq2))
            return P.adjust(same_le(result), add(t0, t1), add(add(t2, t3), twice(Z)))
        return cases(rule, case(0), case(1))

    def take(idx, lts, vals):
        if idx == 4:
            return provepoint(lts, vals)
        source = many(base[2 * (idx % 2)], (y, ly), [ci, cj][idx // 2])
        return get(source, as0[idx], lambda lt, g: take(idx + 1, [*lts, lt], [*vals, g]))
    ordered = intro_all(bs, intros(preds, take(0, [], [])))
    roots = [hyp(graph(s)(j, inner, n, Z, i)) for s, i in [(rev, v), (1 - rev, w)]]

    def constant(i, t):
        raw = many(values[i][3], (y, ly), (a, hyp(LT(a, top))), (t, hyp(LT(t, top))))
        item = hyp(graph(i ^ rev)(j, inner, n, y, a))
        return intro_all([(y, u), (a, top)], intro(item.f, apply(raw, item, roots[i])))
    value = apply(trial, ordered, constant(0, v), constant(1, w))
    done = P.adjust(value, v, add(w, err))
    return intro_all([(v, top), (w, top)], intros([p.f for p in roots], done))


def prove():
    host = at(expand.copy('matrix_energy', PN.edge0), *args, n, u, comp, cell, unit, e, err)
    fr0, host = elims(host, 11)
    dy = hyp(Y.dy(u))
    br = hyp(PN.changegraph(branches(), PN.edge0))
    rest, final = elims(use(host, proj(dy, 0)), 8)
    trees = list(map(hyp, rest[:2]))
    base = list(map(hyp, rest[2:6]))
    exact = list(map(hyp, rest[6:]))
    neq = hyp(-EQ(inner, j))
    source = hyp(needed())
    fact = apply(many(source, (j, hyp(LT(j, q))), (inner, hyp(LT(inner, q)))), neq)

    def finish(_, rule):
        return pair(*[swap(dy, br, trees, base, exact, rule, i) for i in [0, 1]])
    both0 = get(fact, mask, finish)

    def give0(i):
        p, q = vv(835, 2)
        ps = [(p, top), (q, top)]
        row = many(proj(both0, i), (p, hyp(LT(p, top))), (q, hyp(LT(q, top))))
        pr = intro_all(ps, intro(neq.f, row))
        form = intro_all([(j, C.q), (inner, C.q), (v, top), (w, top)], many(pr, (v, hyp(LT(v, top))), (w, hyp(LT(w, top)))))
        return intro_all([(C.j, C.q)], inst(form, C.j, hyp(LT(C.j, C.q))))
    result = apply(final, give0(0), give0(1))
    return gens([*args, n, u, comp, cell, unit, e], intros([*fr0, dy.f, br.f, *rest, source.f], result))


if __name__ == '__main__':
    start1(sys.argv[1])
    W.finish(prove())
