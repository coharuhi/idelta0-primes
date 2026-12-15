"""Simultaneous comparison between an aligned interval tree and finitely many cube trees.

The invariant reads each cube at the left endpoint of the aligned block.
Only that representative, and its single-bit neighbor, have to be compared.
"""
from block_clock import *
from locations import branch


def aligned(T, u, c, f):
    t, k, v, w, x, y = vv(1310, 6)
    idx = [(t, suc(u)), (k, u)]
    cap = suc(c)
    hs = [dy(t), LE(mul(t, suc(k)), u)]
    guard = [dy(t), LE(mul(twice(t), suc(k)), u), T(twice(t), k, v), T(t, twice(k), x), T(t, suc(twice(k)), y)]
    return [every(idx, hs, Bex(v, cap, T(t, k, v))),
            every([*idx, *ran([v, x, y], cap)], guard, pairlaw(v, x, y, f))]


def basic(T, n, u, c, e, loc):
    k, y, l, r, a, b, d = vv(3302, 7)
    cap = suc(c)
    coords = [(k, n), (y, u), (l, u), (r, u), *ran([a, b, d], cap)]
    hs = [branch(n, u, loc, k, y, l, r), T(suc(k), y, a), T(k, l, b), T(k, r, d)]
    return [Ball(k, suc(n), Ball(y, u, Bex(a, cap, T(k, y, a)))), every(coords, hs, pairlaw(a, b, d, e))]


def point(i):
    return lambda k, y, v: tagged(300 + i, [k, y], v)


def multiply(*xs):
    t = xs[0]
    for x in xs[1:]:
        t = mul(t, x)
    return t


class Comparison:
    def __init__(self, n, u, caps, fees, weights, positive, constant, graphs=None, loc=mask_at):
        self.n, self.u = n, u
        self.limits = list(map(suc, caps))
        self.positive = positive
        self.weights = weights
        self.constant = constant
        self.size = len(caps)
        self.names = vv(1510, self.size)
        self.graphs = graphs or [point(i) for i in range(self.size)]
        self.price = total([mul(w, f) for w, f in zip(weights, fees)])
        self.loc = loc
        self.rules = [aligned(self.graphs[0], u, caps[0], fees[0])]
        self.rules.extend(basic(T, n, u, c, e, loc) for c, e, T in zip(caps[1:], fees[1:], self.graphs[1:]))

    def inputs(self):
        return [f for rules0 in self.rules for f in rules0]

    def inequality(self, vs, k=None):
        items = [mul(w, v) for w, v in zip(self.weights, vs)]
        left0 = total([self.constant] + [v for v, sgn in zip(items, self.positive) if not sgn])
        right0 = total([v for v, sgn in zip(items, self.positive) if sgn])
        if k is not None:
            right0 = add(right0, mul(k, self.price))
        return LE(left0, right0)

    def readings(self, k, t, p, y, vs):
        return [self.graphs[0](t, p, vs[0]), *[T(k, y, v) for T, v in zip(self.graphs[1:], vs[1:])]]

    def indices(self):
        return list(zip(self.names, self.limits))

    def leaves(self):
        p = V(1501)
        return every([(p, self.u), *self.indices()], self.readings(W.Z, W.O, p, p, self.names), self.inequality(self.names))

    def invariant(self, k, t):
        p = V(1501)
        fits = LE(mul(t, suc(p)), self.u)
        return every([(p, self.u), *self.indices()], [fits, *self.readings(k, t, p, mul(t, p), self.names)], self.inequality(self.names, k))

    def result(self):
        return every(self.indices(), self.readings(self.n, self.u, W.Z, W.Z, self.names), self.inequality(self.names, self.n))


def compare(signs):
    m = len(signs)
    N, A0, n, u, const = prefix = vv(1470, 5)
    caps, fees, weights = [vv(k, m) for k in [1475, 1483, 1491]]

    def loc(k, d):
        return position(A0, k, d)
    cmp = Comparison(n, u, caps, fees, weights, signs, const, loc=loc)
    vs = cmp.names
    k, t = vv(1297, 2)
    p = V(1501)
    lefts, rights = vv(1520, m), vv(1530, m)
    hs = [*clock_terms(N, A0, n, u), *cmp.inputs(), cmp.leaves()]
    data = list(map(hyp, hs))
    nodes = [list(map(hyp, rule)) for rule in cmp.rules]
    pos = proj(proj(data[5], 0), 0)
    norm, adj, derive = setup_normal()

    def clock(x, y):
        tag, args = locate(x)
        if tag == 298 and len(args) == 2:
            return cmp.invariant(*args)
        return R(x, y)
    lemma = law(expand.copy('block_clock', clock), N, A0, n, u, *data[:6])
    values = slots0(cmp.indices())
    lp = hyp(LT(p, u))

    def entries(k, t, y):
        return list(map(hyp, cmp.readings(k, t, p, y, vs)))
    initial = entries(W.Z, W.O, mul(W.O, p))

    def simplify(inputs, k, e):
        return [inputs[0], *[rw(e, lambda w: T(k, w, v), read) for T, v, read in zip(cmp.graphs[1:], vs[1:], inputs[1:])]]
    at0 = apply(many(data[-1], (p, lp), *values), *simplify(initial, W.Z, Y.one_l(p)))

    def args(f):
        _, hi, lo = W.expr[-f]
        return lo, hi
    start = adj(at0, *args(cmp.inequality(vs, W.Z)))
    base = intro_all([(p, u), *cmp.indices()], intros([LE(mul(W.O, suc(p)), u), *[v.f for v in initial]], start))
    assert base.f == cmp.invariant(W.Z, W.O)
    lk, lt = hyp(LT(k, n)), hyp(LT(t, u))
    needs = [dy(t), loc(k, t), LE(twice(t), u), cmp.invariant(k, t)]
    dt, here, room, earlier = map(hyp, needs)
    b = twice(t)
    fit = hyp(LE(mul(b, suc(p)), u))
    children = [twice(p), suc(twice(p))]
    a0, a1 = children
    ft1 = adj(fit, mul(t, suc(a1)), u)
    pt = proj(dt, 0)
    ft0 = le_le(D.times_l(pt, weak_lt(at(D.gt, a1))), ft1)

    def cell(index, bound):
        li = lt_le(at(D.gt, index), le_le(D.factor(pt, suc(index)), bound))
        y = mul(t, index)
        ly = lt_le(D.mul_l(pt, at(D.gt, index)), bound)
        calls = [law(nodes[0][0], t, weak_lt_succ, index, li, dt, bound)]
        calls.extend(law(pair[0], k, lt_trans(lk, at(D.gt, n)), y, ly) for pair in nodes[1:])
        return li, ly, calls
    weak_lt_succ = lt_trans(lt, at(D.gt, u))
    li, ly, c0 = cell(a0, ft0)
    lj, lz, c1 = cell(a1, ft1)
    y, z = mul(t, a0), mul(t, a1)
    top = mul(b, p)
    flip0 = law(previous('block_flip'), u, p, t, dt)
    edge = pair(refl(y), give(parts(branch(n, u, loc, k, y, y, z), 2)[1], t, lt, pair(here, flip0)))
    current = entries(suc(k), b, top)
    shifted = simplify(current, suc(k), norm(top, y))

    def work(bounds, recs):
        ls, rs = list(zip(lefts, bounds[:m])), list(zip(rights, bounds[m:]))
        left0 = apply(many(earlier, (a0, li), *ls), ft0, *recs[:m])
        right0 = apply(many(earlier, (a1, lj), *rs), ft1, *recs[m:])
        paid = []
        for i in range(m):
            if i:
                pr = law(nodes[i][1], k, lk, y, ly, y, ly, z, lz, *values[i], *ls[i], *rs[i], edge)
            else:
                pr = law(nodes[i][1], t, weak_lt_succ, p, lp, *values[i], *ls[i], *rs[i], dt, fit)
            result = apply(pr, shifted[i], recs[i], recs[m + i])
            paid.append(P.scale(weights[i], proj(result, int(signs[i]))))
        lo, hi = args(cmp.inequality(vs, suc(k)))
        return Y.halve_le(derive(twice(lo), twice(hi), left0, right0, *paid))
    next0 = choose_all(list(zip(lefts + rights, c0 + c1)), work)
    fresh = intro_all([(p, u), *cmp.indices()], intros([fit.f, *[v.f for v in current]], next0))
    advance = intro_all([(k, n), (t, u)], intros(needs, fresh))
    assert advance.f == advance_clock(n, u, cmp.invariant, loc)
    end = apply(lemma, base, advance)
    final0 = list(map(hyp, cmp.readings(n, u, W.Z, W.Z, vs)))
    root = simplify(final0, n, flip(pa(9, u)))
    whole = apply(many(end, (W.Z, pos), *values), adj(pa(15, u), mul(u, suc(W.Z)), u), *root)
    out = intro_all(cmp.indices(), intros([f.f for f in final0], whole))
    assert out.f == cmp.result()
    return gens([*prefix, *caps, *fees, *weights], intros(hs, out))
