"""Cancellation on XOR pairs gives a comparison of the two unshifted roots."""
from pairednodes import *
import pairednodes as PN


def setup0(path):
    PN.init(path)
    global n, u, k, y, l, r, a, b, d, v, s, t, Z, O, limit, e
    n, u, k, y, l, r, a, b, d, v, s, t = vv(3300, 12)
    Z, O = W.Z, W.O
    limit, e = PN.limit, PN.e


def replace(q, z):
    op, args = locate(q)
    if op in [23, 24] and len(args) == 2:
        return together(op - 23, *args, z)
    return edge0(q, z)


def prove():
    dy = hyp(Y.dy(u))
    common = changegraph(branches(), edge0)
    exists, c0, c1 = split(use(at(reuse.copy('pairednodes'), n, u, limit, e), dy), 3)
    one = proj(proj(use(at(reuse.copy('xormask'), u), dy), 0), 1)
    p, q, loss = vv(3380, 3)
    x, h, g, x0, h0, g0 = vv(3365, 6)
    left0 = list(map(hyp, cond(0)))
    right0 = list(map(hyp, cond(1)))
    fst, snd = apply(c0, *left0), apply(c1, *right0)
    initial = every([(y, u), (x, u), (h, limit), (g, limit), (h0, limit), (g0, limit)],
        [shifted(y, x), tree(0, Z, y, h), tree(0, Z, x, g), tree(1, Z, y, h0), tree(1, Z, x, g0)],
        LE(add(h, g), add(add(h0, g0), twice(loss))))

    def root(i, p):
        return every([(y, u), (a, limit)], [tree(i, n, y, a)], EQ(a, p))
    r0, r1 = hyp(root(0, p)), hyp(root(1, q))
    result = apply(at(expand.copy('linearorder', replace), n, u, twice(limit), twice(limit), twice(e), twice(e), O, O, twice(loss)),
        hyp(common), *split(fst), *split(snd))
    ly = hyp(LT(y, u))
    t0 = hyp(together(0, Z, y, a))
    t1 = hyp(together(1, Z, y, v))

    def compare(lx, lh, lg, f, lx0, lh0, lg0, f0):
        m, lhit, rhit, eq = split(f, 4)
        m0, lhit0, rhit0, eq0 = split(f0, 4)
        same = apply(many(one, (y, ly), (x0, lx0), (x, lx)), m0, m)
        changed = rw(same, lambda t: tree(1, Z, t, g0), rhit0)
        claim = apply(many(hyp(initial), (y, ly), (x, lx), (h, lh), (g, lg), (h0, lh0), (g0, lg0)), m, lhit, rhit, lhit0, changed)
        raw = left(flip(eq), right(lift(flip(eq0), lambda z: add(z, twice(loss))), claim))
        return P.adjust(raw, mul(O, a), add(mul(O, v), twice(loss)))
    value = wrap_ex(t0, [x, h, g], lambda *ps: wrap_ex(t1, [x0, h0, g0], lambda *qs: compare(*ps, *qs)))
    leaves = intro_all([(y, u), (a, twice(limit)), (v, twice(limit))], intros([t0.f, t1.f], value))
    top = use(at(use(result, leaves), n), pa(15, n))
    pos = proj(dy, 0)

    def resolves(i, w, term, law, pr):
        def read(lx, lh, lg, info):
            _, hit1, hit2, e0 = split(info, 4)
            x1 = use(many(law, (Z, pos), (h, lh)), hit1)
            x2 = use(many(law, (x, lx), (g, lg)), hit2)
            return trans(e0, P.both(x1, x2, add))
        return wrap_ex(pr, [x, h, g], read)

    def last(la, lv, left0, right0):
        first = resolves(0, p, a, r0, left0)
        second = resolves(1, q, v, r1, right0)
        bound = apply(many(top, (Z, pos), (a, la), (v, lv)), left0, right0)
        bound = left(lift(first, lambda t: mul(O, t)), bound)
        y0 = add(twice(loss), mul(n, twice(mul(O, twice(e)))))
        bound = right(lift(second, lambda t: add(mul(O, t), y0)), bound)
        return Y.halve_le(P.adjust(bound, twice(p), twice(add(q, add(loss, mul(n, twice(e)))))))

    def have(pr):
        return many(proj(pr, 0), (n, at(D.gt, n)), (Z, pos))
    finished = get(have(fst), a, lambda la, l0: get(have(snd), v, lambda lv, r0: last(la, lv, l0, r0)))
    pre = [dy.f, common, *[p.f for p in [*left0, *right0]], initial, r0.f, r1.f]
    return gens([n, u, limit, e, p, q, loss], intros(pre, finished))


if __name__ == '__main__':
    setup0(sys.argv[1])
    W.finish(prove())
