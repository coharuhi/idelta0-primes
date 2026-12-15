"""A tree added to its XOR translate, on the same edges and with twice the error."""
from linearorder import *
from xormask import graph
from halves import change
import linearorder as LO, inst as expand


def init(path):
    start(path)
    global n, u, k, y, l, r, a, b, d, v, s, t, Z, O, limit, e
    n, u, k, y, l, r, a, b, d, v, s, t = vv(3300, 12)
    Z, O = W.Z, W.O
    limit, e = vv(3360, 2)


def shifted(y, z):
    return graph(u, lambda i: R(i, Z), y, z)


def slot(k, i):
    return R(sums.address(4, [k]), i)


def adjacent(k, y, l, r):
    i = V(3330)
    return AND(EQ(l, y), Bex(i, u, AND(slot(k, i), change(u, i, y, r))))


def together(i, k, y, v):
    x, h, p = vv(3362, 3)
    return Bex(x, u, Bex(h, limit, Bex(p, limit, conj(shifted(y, x), tree(i, k, y, h), tree(i, k, x, p), EQ(v, add(h, p))))))


def tag(i, k, y, v):
    return R(sums.address(23 + i, [k, y]), v)


def locate(f):
    from common_anchor import parts
    try:
        return parts(f)
    except (ValueError, AssertionError, IndexError):
        return None, []


def edge0(x, y):
    i, args = locate(x)
    return adjacent(*args) if i == 22 and len(args) == 4 and y == Z else R(x, y)


def changegraph(src, f, *fields):
    @cache
    def edit(x):
        if x < 0:
            return -edit(-x)
        op, *args = W.expr[x]
        if op == 'v':
            return x
        if op == 'R':
            return f(*args)
        return W.syntax(op, *map(edit, args))
    return W.sub(edit(src), limit, fields[0]) if fields else edit(src)


def cond(i):
    return [changegraph(f, edge0) for f in conditions(i, limit, e)]


def install(i):
    def image(x, y):
        tag0, args = locate(x)
        if tag0 == 23 + i and len(args) == 2:
            return together(i, *args, y)
        return edge0(x, y)
    return [changegraph(f, image) for f in conditions(i, twice(limit), twice(e))]


def solve(i, exists, one, comm):
    source, rule = map(hyp, cond(i))
    target, step = install(i)
    x, h, g, x0, h0, g0, x1, h1, g1 = vv(3365, 9)
    lk, ly, ll, lr = [hyp(LT(f, h)) for f, h in [(k, n), (y, u), (l, u), (r, u)]]
    depth = hyp(LT(k, suc(n)))

    def sum_exists(lx, p):
        def first(lh, data):
            def next0(lg, more):
                lower = lt_trans(add_lt(lh, g), D.add_l(limit, lg))
                body = pack(p, data, more, refl(add(h, g)))
                witness = intro_exists(together(i, k, y, add(h, g)), [(x, lx), (h, lh), (g, lg)], body)
                return give(Bex(a, twice(limit), together(i, k, y, a)), add(h, g), lower, witness)
            return get(many(source, (k, depth), (x, lx)), g, next0)
        return get(many(source, (k, depth), (y, ly)), h, first)
    total = intro_all([(k, suc(n)), (y, u)], get(inst(exists, y, ly), x, sum_exists))
    edge = hyp(adjacent(k, y, l, r))
    points = point(k, limit)
    values = [hyp(together(i, k0, p, w)) for k0, p, w in points]

    def finish(records):
        (lx, lh, lg, f), (lx0, lh0, lg0, f0), (lx1, lh1, lg1, f1) = records
        m, ch, ct, eq = split(f, 4)
        m0, ch0, ct0, eq0 = split(f0, 4)
        m1, ch1, ct1, eq1 = split(f1, 4)
        same = apply(many(one, (y, ly), (x0, lx0), (x, lx)), rw(proj(edge, 0), lambda z: shifted(z, x0), m0), m)
        j = V(3374)

        def shifted_edge(lj, moved):
            loc, changed = split(moved)
            flip2 = apply(at(comm, u, j, y, r, x, x1), changed, m, m1)
            goal = adjacent(k, x, x0, x1)
            return pair(same, give(-W.expr[-goal][2], j, lj, pair(loc, flip2)))
        adjacent0 = get(proj(edge, 1), j, shifted_edge)

        def apply0(y, ly, l, ll, r, lr, h, lh, h0, lh0, h1, lh1, br, p, r0, r1):
            return apply(many(rule, (k, lk), (y, ly), (l, ll), (r, lr), (h, lh), (h0, lh0), (h1, lh1)), br, p, r0, r1)
        pre = apply0(y, ly, l, ll, r, lr, h, lh, h0, lh0, h1, lh1, edge, ch, ch0, ch1)
        post = apply0(x, lx, x0, lx0, x1, lx1, g, lg, g0, lg0, g1, lg1, adjacent0, ct, ct0, ct1)
        left0 = twice(add(h, g))
        right0 = add(add(h0, g0), add(h1, g1))

        def direction(idx, l, r):
            return P.adjust(P.plus(proj(pre, idx), proj(post, idx)), l, add(r, twice(twice(e))))
        both = pair(direction(0, left0, right0), direction(1, right0, left0))
        out = rw(flip(eq), lambda p: pairlaw(p, add(h0, g0), add(h1, g1), twice(e)), both)
        out = rw(flip(eq0), lambda q: pairlaw(a, q, add(h1, g1), twice(e)), out)
        return rw(flip(eq1), lambda r: pairlaw(a, b, r, twice(e)), out)

    def gather(index, records):
        if index == 3:
            return finish(records)
        arr = [[x, h, g], [x0, h0, g0], [x1, h1, g1]][index]
        return wrap_ex(values[index], arr, lambda *facts: gather(index + 1, [*records, facts]))
    result = gather(0, [])
    args = [(k, n), (y, u), (l, u), (r, u), *[(h, twice(limit)) for _, _, h in points]]
    law = intro_all(args, intros([edge.f, *[pr.f for pr in values]], result))
    assert target == total.f and step == law.f
    return intros([source.f, rule.f], pair(total, law))


def prove():
    dy = hyp(Y.dy(u))
    exists, one = split(proj(use(at(reuse.copy('xormask'), u), dy), 0))
    comm = reuse.copy('commute')
    out = pack(exists, solve(0, exists, one, comm), solve(1, exists, one, comm))
    return gens([n, u, limit, e], intro(dy.f, out))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())
