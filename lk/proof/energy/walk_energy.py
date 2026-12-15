"""Install all four grid square estimates, including the opposite orientation of the last pair."""
from signed_wires import *
import signed_wires as SW
import pairednodes as PN
from functools import lru_cache


def prepare(path):
    init(path)
    global Z, O, x, u, frame, outer, C, den, f, e, root, n, Q, cell, cutfee, ks, pars, caps, errors, vars0
    Z, O = W.Z, W.O
    x, u, outer, C, den, f, e, root = vv(1800, 8)
    frame = vv(1200, 4)
    n = twice(add(x, twice(O)))
    Q = twice(mul(C, C))
    cell, cutfee = mul(Q, den), mul(Q, f)
    ks = [twice(twice(x)), x, x, n]
    pars = [*frame, x, u, outer, C, den, f, e, root, V(1661), *vv(1300, 2), *vv(1304, 2)]
    caps, errors, vars0 = vv(1400, 27), vv(1430, 27), vv(1480, 54)
    W.sub = lru_cache(maxsize=131072)(W.sub)


def scan(size, limit, func, t, base=3406):
    i, v = vv(base, 2)
    guard = AND(IF(LT(i, size), AND(LT(v, suc(limit)), func(i, v))), IF(LE(size, i), EQ(v, Z)))
    return W.syntax('S', *frame, size, size, t, i, v, guard)


def label(g, i, args, v):
    return R(sums.address(116 + 2 * g + i, args), v)


def matrix(g, diag, i, k, y, v):
    size = ks[g]

    def entry(a, b, t):
        return scan(Q, den, lambda j, f: label(g, i, [k, y, a, b, j], f), t, 875)

    def row(a, t):
        if diag:
            return AND(LT(t, suc(cell)), entry(a, a, t))
        return AND(LT(t, suc(mul(size, cell))), scan(size, cell, lambda b, w: entry(a, b, w), t, 3810))
    return scan(size, outer, row, v)


def edits(t, v):
    tag0, args = PN.locate(t)
    if tag0 is not None and 98 <= tag0 <= 113 and len(args) == 2:
        g, r = divmod(tag0 - 98, 4)
        return matrix(g, (r >= 2) ^ (g == 3), r % 2, *args, v)
    return R(t, v)


def matrix_source(g):
    def edit(t, v):
        tag0, fields = PN.locate(t)
        if tag0 in (51, 52) and len(fields) == 5:
            return label(g, tag0 - 51, fields, v)
        return R(t, v)
    return edit


def br0(dy, each):
    mask = V(1706)

    def edit(x, t):
        return EQ(x, mask) if t == Z else R(x, t)
    exists = gen(mask, proj(proj(use(at(expand.copy('xormask', edit), u), dy), 0), 0))
    k, y, l, r, d = vv(3302, 5)
    ly, lk = hyp(LT(y, u)), hyp(LT(k, n))
    PN.u = u

    def branch(ld, record):
        def pick(lr, sw):
            goal = PN.adjacent(k, y, y, r)
            body = pair(refl(y), give(-W.expr[-goal][2], d, ld, pair(proj(record, 1), sw)))
            return intro_exists(Bex(l, u, Bex(r, u, PN.adjacent(k, y, l, r))), [(y, ly), (r, lr)], body)
        return get(inst(at(exists, d), y, ly), r, pick)
    return intro_all([(k, n), (y, u)], get(inst(each, k, lk), d, branch))


def prove(loader=expand.copy):
    names = ['shifted_grid', 'lane_grid', 'lane_grid', 'original_grid']
    raw = []
    for i, name in enumerate(names + ['walk_moves']):
        raw.append(loader(name, matrix_source(i) if i < 4 else edits))
        raw = W.checkpoint(raw, [])
        print('copied', name, W.total_lines, len(W.expr), flush=True)
    main = raw[-1]
    forest = []
    inputs = []
    bound = []
    roots = []
    order = []
    compar = []

    def unique(hs):
        for h in hs:
            if h not in inputs:
                inputs.append(h)
    for i, size in enumerate(ks):
        p = [*frame, n if i == 3 else x, outer, u, C, den, f, e, root]
        if i in (1, 2):
            p.append([Z, O][i - 1])
        lemma = at(raw[i], *p)
        pre, lemma = elims(lemma, 8)
        unique(pre)
        if i == 0:
            br = br0(hyp(pre[0]), hyp(pre[1]))
        if i in (1, 2):
            lemma = use(lemma, pa(5, O) if i == 1 else pa(15, O))
        hs, lemma = elims(lemma, 11)
        unique(hs)
        hs, lemma = elims(use(lemma, br), 4)
        unique(hs)
        f0, d0, f1, d1, leaf, cmp, rev = split(proj(lemma, 1), 7)
        for diag in ([False, True] if i != 3 else [True, False]):
            for side in ([d0, d1] if diag else [f0, f1]):
                forest.extend(split(side, 4)[:2])
            bound.append(mul(size, outer))
            order.append(mul(size, cutfee) if diag else mul(size, mul(size, cutfee)))
        price = mul(size, mul(size, mul(n, twice(cutfee))))
        roots.append(price)
        vs = vars0[38 + 4 * i:42 + 4 * i]
        cap = suc(mul(size, outer))
        bs = [(v, hyp(LT(v, cap))) for v in vs]
        # The last pair in walk_moves is (original diagonal, original square).
        qt = many(cmp, *bs) if i < 3 else many(rev, *[bs[j] for j in (3, 2, 1, 0)])
        h, q0 = elims(qt, 4)
        a, b, c, d = vs
        _, adjust, _ = setup_normal([price])
        q0 = adjust(q0, add(d, a), add(add(c, price), b))
        if i == 3:
            h = h[::-1]
        compar.append(intro_all([(v, cap) for v in vs], intros(h, q0)))

    def kept(arr):
        return [*arr[:3], *arr[3:19:2]]
    params = [x, u, den, *pars[-5:], *kept(caps), *bound, *kept(errors), *order, *roots]
    print('applying', len(inputs), len(params), W.total_lines, flush=True)
    step = at(main, *params)
    hs, step = elims(step, 4 + 16 + 12)
    unique(hs)
    step = apply(step, *forest)
    hs, step = elims(step, 1)
    unique(hs)
    step = apply(step, *compar)
    return gens([*pars, *kept(caps), *kept(errors)], intros(inputs, step))


if __name__ == '__main__':
    prepare(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
