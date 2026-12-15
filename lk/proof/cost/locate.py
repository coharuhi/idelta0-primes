"""The same evaluations pay for moments and supply a packed common anchor."""
from common_anchor import *


def init_all(path):
    init(path)
    global n, Y, d, D0, y, c, z, i, G, W0, K, L0, m, rad, frame, j, k, vars0
    n, _, Y, d, D0, y, c, z, i = vs(550, 9)
    G, W0, K, rad = map(V, [580, 582, 3700, 652])
    j, k = vs(650, 2)
    m, L0 = mul(rad, rad), mul(rad, G)
    frame = [V(451), V(452), V(480), V(500), V(481), V(482)]
    vars0 = frame + [n, Y, d, D0, G, W0, K, rad]


def hit(y, i, c, x):
    return tagged(30, y, i, c, x)


def through(y, c, z, i):
    a, b = vs(3720, 2)
    return Bex(a, rad, Bex(b, rad, conj(EQ(z, add(mul(rad, b), a)), hit(y, i, c, a), hit(y, i, n, b))))


def mapper(a, b):
    if b != W.Z:
        return R(a, b)
    try:
        tag, xs = parts(a)
    except (ValueError, AssertionError, IndexError):
        return R(a, b)
    return through(*xs) if tag == 25 else R(a, b)


def lifting(a, b):
    try:
        tag, xs = parts(a)
    except (ValueError, AssertionError, IndexError):
        return R(a, b)
    if tag < 2:
        return R(address(20, [y, xs[0], (j, k)[tag]]), b)
    if tag == 2:
        return R(address(31, xs), b)
    assert tag in [3, 4] and b == W.Z
    return hit(y, xs[0], (j, k)[tag - 3], xs[1])


def guards_of(pr):
    r = []
    while pr.f > 0 and W.expr[pr.f][0] == '|':
        a = -W.expr[pr.f][1]
        r.append(a)
        pr = use(pr, hyp(a))
    return r, pr


def localize(guard, p):
    return many(p, *[(a, hyp(LT(a, b))) for a, b in guard])


def solve():
    restrictions, done = guards_of(at(expand.copy('decoder', mapper), *frame, n, m, Y, d, D0, G, L0, W0, K))
    assert len(restrictions) == 45
    hyps = [a for idx, a in enumerate(restrictions) if idx not in (26, 27, 41, 42)]

    def include(f):
        if f not in hyps:
            hyps.append(f)
        return hyp(f)
    positive = include(LT(W.Z, rad))
    necessary, fin = guards_of(at(expand.copy('balance', lifting), *frame, m, rad, G))
    assert len(necessary) == 42
    axes = [(y, Y), (j, n), (k, suc(n))]
    sep = -EQ(k, j)

    def close0(p):
        return intro_all(axes, intro(sep, p))
    pairconds = {}
    for idx, f in enumerate(necessary):
        if f in hyps:
            p = hyp(f)
        elif 5 <= idx < 11:
            w = idx - 5
            v = V(1550)
            raw = inst(hyp(restrictions[16 + w % 3]), y, hyp(LT(y, Y)))
            p = gen(v, at(raw, v, (j, k)[w // 3]))
        elif 23 <= idx <= 30:
            p = use(localize(axes, include(bounded_all(axes, IF(sep, f)))), hyp(sep))
            pairconds[idx] = close0(p)
        else:
            p = include(f)
        assert f == p.f
        fin = cut(p, fin)
    # The final weight sum is one and the same arithmetic graph on both axes.
    col, pair0 = split(fin)
    a = V(2600)
    B = frame[3]
    la = hyp(LT(a, B))

    def specialize(p, components):
        first = inst(p, a, la)
        graph = -W.expr[first.f][1]
        q = use(first, hyp(graph))
        for _ in range(components):
            q = inst(q, W0, include(LT(W0, B)))
            q = use(q, include(-W.expr[q.f][1]))
        goal = mul(m, W0 if components == 1 else mul(W0, W0))
        return close0(gen(a, intros([la.f, graph], as_eq(q, a, goal))))
    column = specialize(col, 1)
    moment = specialize(pair0, 2)
    ly, lc = hyp(LT(y, Y)), hyp(LT(c, n))

    def ne(eq0, lt0):
        s, t = D.data(lt0)
        return prove_by_contra(eq0, L(hyp(EQ(s, t)), lt0) if eq0 == EQ(s, t) else L(flip(hyp(eq0)), lt0), pa(15, t))

    def with_extra(p):
        return use(many(p, (y, ly), (c, lc), (n, at(D.gt, n))), ne(EQ(n, c), lc))
    u, v = vs(507, 2)
    lu, lv = hyp(LT(u, n)), hyp(LT(v, n))
    single = use(many(column, (y, ly), (u, lu), (n, at(D.gt, n))), ne(EQ(n, u), lu))
    single = intro_all([(y, Y), (u, n)], single)
    strict = LT(v, u)
    double = use(many(moment, (y, ly), (u, lu), (v, lt_trans(lv, at(D.gt, n)))), ne(EQ(v, u), hyp(strict)))
    dual = inst(double, a, la)
    graph = -W.expr[dual.f][1]
    double = intro_all([(y, Y), (u, n), (v, n), (a, B)], intro(graph, intro(strict, use(dual, hyp(graph)))))
    # Now split the packed choice z < R^2. The second coordinate is the
    # value of the auxiliary column n (the common quadratic coefficient).
    x0, b0, x1, b1, w = vs(3730, 5)
    eta = V(570)
    z0 = V(575)
    lz = hyp(LT(z, m))

    def cover(_, lx, eq0):
        low = D.under(rad, z, positive, b0, x0, lx, eq0)[0]
        left0 = le_lt(low, lz)
        lb = prove_by_contra(LE(rad, b0), left0, D.times_l(positive, hyp(LE(rad, b0))))
        has = many(with_extra(pairconds[29]), (x0, lx), (b0, lb))

        def witness(lw, hits):
            proof = intro_exists(through(y, c, z, w), [(x0, lx), (b0, lb)], pair(eq0, hits))
            return give(Bex(eta, m, through(y, c, z, eta)), w, lw, proof)
        return get(has, w, witness)
    covered = wrap_ex(at(use(at(D.div, rad), positive), z), [b0, x0], cover)
    covered = intro_all([(y, Y), (c, n), (z, m)], covered)
    left0 = hyp(through(y, c, z0, i))
    right0 = hyp(through(y, c, z, i))

    def unpacked(lx, lb, h0):
        def other(lu, lv, h1):
            e0, hx, hb = split(h0, 3)
            e1, hu, hv = split(h1, 3)

            def same(idx, x, v, lx, lv, a, b):
                return apply(many(with_extra(pairconds[idx]), (i, hyp(LT(i, m))), (x, lx), (v, lv)), a, b)
            xx = same(26, x0, x1, lx, lu, hx, hu)
            bb = same(28, b0, b1, lb, lv, hb, hv)
            return combine(e0, eqop(lift(bb, lambda t: mul(rad, t)), xx, add), flip(e1))
        return wrap_ex(right0, [x1, b1], other)
    equal = wrap_ex(left0, [x0, b0], unpacked)
    uniq = intro_all([(y, Y), (c, n), (i, m), (z0, m), (z, m)], intros([left0.f, right0.f], equal))
    for idx, pr in [(26, single), (27, double), (41, covered), (42, uniq)]:
        assert restrictions[idx] == pr.f, (idx, show(restrictions[idx], 8), show(pr.f, 8))
        done = cut(pr, done)
    return gens(vars0, intros(hyps, done))


if __name__ == '__main__':
    init_all(sys.argv[1])
    W.finish(solve())
