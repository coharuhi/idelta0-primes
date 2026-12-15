"""One comparison for four aligned trees, allowing two variable coefficients."""
from tree_blocks import *
import tree_blocks as B


def node(i, t, k, v):
    return literal(194 + i, [t, k], v)


def side(a, x, y):
    return add(x, mul(a, y))


def fee(a, b, g):
    return mul(add(add(twice(W.O), a), b), g)


def prove():
    Z, O = W.Z, W.O
    q, m, J, Q, N, A, g = B.rad
    t, k, c = B.t, B.k, B.c
    eq, adj, derive = setup_normal()
    a, b = vv(1540, 2)
    parents = vv(1542, 4)
    ls = vv(1546, 4)
    rs = vv(1550, 4)
    cap = suc(A)
    hs = [conj(*typed(lambda t, k, v: node(i, t, k, v), N, A, g)) for i in range(4)]
    inputs = [split(hyp(h), 3) for h in hs]

    def row(t, k, vs):
        return [node(i, t, k, value) for i, value in enumerate(vs)]

    def goal(vs, loss):
        return LE(side(a, *vs[:2]), add(side(b, *vs[2:]), loss))
    E = fee(a, b, g)
    terms = [(v, cap) for v in parents]
    fields = [(k, N), *terms]
    pos = [(v, hyp(LT(v, u))) for v, u in terms]
    lk = hyp(LT(k, N))
    before = hyp(every(fields, row(O, k, parents), LE(side(a, *parents[:2]), side(b, *parents[2:]))))

    def hypothesis(t):
        return [fit(t, k), *row(t, k, parents)]

    def claim(t, c):
        return every(fields, hypothesis(t), goal(parents, mul(c, E)))

    def wrap(t, p):
        return intro_all(fields, intros(hypothesis(t), p))
    begin = apply(many(before, (k, lk), *pos), *map(hyp, row(O, k, parents)))
    init = wrap(O, adj(begin, *reversed(D.data(hyp(goal(parents, mul(Z, E)))))))
    dt = hyp(smooth.dy(t))
    past = hyp(claim(t, c))
    parent = hyp(fit(twice(t), k))
    lt, left0, right0 = step_data(t, k, lk, dt, parent)

    def ask(info, i):
        j, lj, ok = info
        return at_node(inputs[i][0], t, lt, j, lj, dt, ok)

    def choose(info, vs, fn, out):
        if len(out) == 4:
            return fn(out)
        i = len(out)
        return get(ask(info, i), vs[i], lambda l, p: choose(info, vs, fn, out + [(l, p)]))

    def advance(left1, right1):
        def old(info, vs, data):
            j, lj, ok = info
            return apply(many(past, (j, lj), *[(v, x[0]) for v, x in zip(vs, data)]), ok, *[x[1] for x in data])
        l = old(left0, ls, left1)
        r = old(right0, rs, right1)

        def step(i):
            call = many(inputs[i][2], (t, lt), (k, lk), pos[i], (ls[i], left1[i][0]), (rs[i], right1[i][0]))
            res = apply(call, dt, parent, hyp(node(i, twice(t), k, parents[i])), left1[i][1], right1[i][1])
            return proj(res, 0 if i < 2 else 1)
        val = hyp(goal(parents, mul(suc(c), E)))
        y, x = D.data(val)
        return smooth.halve_le(derive(twice(x), twice(y), l, r, step(0), P.scale(a, step(1)), step(2), P.scale(b, step(3))))
    step = choose(left0, ls, lambda l: choose(right0, rs, lambda r: advance(l, r), []), [])
    rule = gens([t, c], intros([dt.f, past.f], wrap(twice(t), step)))
    data = install_height(claim, init, rule)

    def finish(lc, proof):
        raw = apply(many(proof, (Z, proj(B.slots, 0)), *pos), fits_zero(), *map(hyp, row(N, Z, parents)))
        y, x = D.data(hyp(goal(parents, mul(B.dmax, E))))
        return derive(x, y, raw, P.scale(E, D.from_succ(c, B.dmax, lc)))
    end = intro_all(terms, intros(row(N, Z, parents), get(data, c, finish)))
    return gens([*B.rad, a, b], intros([*B.first, *hs, before.f], end))


if __name__ == '__main__':
    init_blocks(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
