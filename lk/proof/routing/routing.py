"""Connect the coordinate tensor extension to the packed decoder, over LK."""
from selected import *
import offdiag as O, genuine as G, genuine_score as D0
import product as PP, field as FF, tensor_schema, algebra as alg, polynomial as PN
from slots import trace
from dataclasses import dataclass
from functools import cache
sys.setrecursionlimit(100000)


def packnum(xs, rad):
    if len(xs) == 1:
        return xs[0]
    h = len(xs) // 2
    b = rad
    while h > 1:
        b = mul(b, b)
        h //= 2
    k = len(xs) // 2
    return PP.write_pair(b, packnum(xs[:k], rad), packnum(xs[k:], rad))


def index(xs, b):
    v = W.Z
    for z in reversed(xs):
        v = add(mul(v, b), z)
    return v


def deg(x):
    d = W.Z
    for _ in range(32):
        d = add(d, twice(x))
    return d


def law():
    # Keep the radix atomic throughout ring normalization.
    r = V(1760)
    return gen(r, PN.identity_eq(index(ys, r), packnum(ys, r)))


def grid(y):
    return R(y, W.Z)


def encode():
    out = []

    def save(q, graph):
        out.append(graph)
        return EQ(q, q)
    base = tensor_schema.tensor(32, 'full', q=q, h=G.poly, K=K, var=V, zero=W.Z, one=W.O,
            add=add, mul=mul, eq=EQ, lt=LT, op=FF.graph, R=R, both=AND, conj=conj, arrow=chain,
            some=Bex, every=Ball, all_=A, read=bl.read, trace=trace, fixed=width, disagree=save)
    return -W.expr[-base][1], out[0]


def start(path, outer=False):
    global n, q, K, d, s, width, ys, aa, bb, xx, coords, par, hyps, model, data, op, xy, ly, lq, groups, steps, zero
    C.init0(path, 5)
    width = V(3821)
    n, q = C.n, C.q
    s = C.s = PP.s = suc(width)
    d = C.h = deg(width)
    PP.ps = at(D.zgt, width)
    xy = hyp(LT(width, q))
    PP.side = use(at(D.DISC, width, q), xy)
    a = PP.Scalar.__new__(PP.Scalar)
    PP.Array.__init__(a, s, q, PP.ps, PP.pq)
    for t in range(5):
        a = PP.Square(a, t)
    C.a = a
    O.symbols()
    K = G.bank
    D0.q, D0.n, D0.B = G.q, G.n, G.Pass.B
    G.label = D0.label
    G.tagged = lambda k, y: grid(y) if k == 24 else tagged(k, y)
    D0.answer = answer
    zero = W.Z
    ys, aa, bb, xx, coords = [vs(j, 32) for j in (1050, 1100, 1150, 1260, 3651)]
    par = [n, width, G.poly, G.alpha]
    hyps = [PP.field0.f, xy.f, G.conditions[0], G.conditions[2], G.conditions[3], G.lt_d.f]
    model, data = encode()
    op = FF.prior(q, PP.field0)
    ly = [hyp(LT(u, s)) for u in ys]
    lq = [lt_le(p, PP.side) for p in ly]
    groups = list(zip(ys, aa, bb))
    steps = [(z, lq[j] if z == ys[j] else hyp(LT(z, q))) for j, axis in enumerate(groups) for z in axis]


def graph(xs, v):
    f = data(W.Z, v)
    for u, x in zip(coords, xs):
        f = W.sub(f, u, x)
    return f


def answer(x, v):
    return PP.exists_([(z, q) for z in coords], AND(EQ(x, packnum(coords, q)), data(W.Z, v)))


@dataclass
class Tree:
    v: int
    lt: Fact
    part: object = None
    kids: tuple = ()

    def arg(self):
        return self.v, self.lt

    def same(self, u, e):
        if not self.kids:
            return [e]
        a = u.part
        b = PP.Parts(self.v, a.base, a.pos, a.xs, a.bounds, trans(e, a.eq))
        l, r = self.part.same(b)
        return self.kids[0].same(u.kids[0], l) + self.kids[1].same(u.kids[1], r)


def join(p, A, B):
    r = PP.assemble(p, A.lt, B.lt)
    assert r.xs == (A.v, B.v)
    return Tree(r.v, PP.packed(p, A.lt, B.lt), r, (A, B))


def vector(a, values, which):
    if isinstance(a, PP.Scalar):
        return values[0]
    k = len(values) // 2
    return join(getattr(a.old, which), vector(a.old, values[:k], which), vector(a.old, values[k:], which))


def packed_vectors():
    Y = vector(C.a, [Tree(*z) for z in zip(ys, ly)], 'py')
    pts = [join(PP.pq, Tree(z, hyp(LT(z, q))), Tree(w, hyp(LT(w, q)))) for z, w in zip(aa, bb)]
    I = vector(C.a, pts, 'pm')
    return Y, I


def decompose(a, which, v, l, names, fn):
    if isinstance(a, PP.Scalar):
        if which == 'py':
            return fn([l], refl(v))
        return PP.unpacked(q, PP.pq, refl(a.m), v, l, [next(names), next(names)], lambda P: fn(list(P.bounds), P.eq))
    p = getattr(a.old, which)
    base = D.data(p)[1]

    def branch(P):
        def low(ls, x):
            def high(rs, y):
                return fn(ls + rs, combine(P.eq, lift(x, lambda u: PP.write_pair(base, u, P.xs[1])),
                                           lift(y, lambda u: PP.write_pair(base, D.data(x)[1], u))))
            return decompose(a.old, which, P.xs[1], P.bounds[1], names, high)
        return decompose(a.old, which, P.xs[0], P.bounds[0], names, low)
    return PP.unpacked(base, p, refl(mul(base, base)), v, l, [next(names), next(names)], branch)


def point_uniqueness():
    # First prove agreement for arbitrary representations of the same point.
    xs = vs(1295, 32)
    u, v = vs(1330, 2)
    left0, right0 = [vector(C.a, [Tree(z, hyp(LT(z, q))) for z in zz], 'pr') for zz in [xx, xs]]
    e = hyp(EQ(left0.v, right0.v))
    eqs = left0.same(right0, e)
    a, b = hyp(graph(xx, u)), hyp(graph(xs, v))
    moved = b
    ss = list(xs)
    for k, eq in enumerate(eqs):
        moved = rw(flip(eq), lambda t: graph(ss[:k] + [t] + ss[k + 1:], v), moved)
        ss[k] = xx[k]
    args = [(x, hyp(LT(x, q))) for x in xx]
    only = proj(many(cells, *args), 1)
    form = many(at(only, W.Z), (u, hyp(LT(u, q))), (v, hyp(LT(v, q))))
    same = apply(form, a, moved)
    return intro_all([(z, q) for z in [*xx, *xs, u, v]], intros([e.f, a.f, b.f], same))


def chosen_at(X, args, v, lv, value):
    raw = answer(X.v, v)
    yes = intro_exists(raw, args, pair(refl(X.v), value))
    a = V(4060)
    la = hyp(LT(a, v))
    test = answer(X.v, a)
    xs = vs(1295, 32)

    def other(*proofs):
        ls = proofs[:-1]
        e, f = split(proofs[-1])
        eq = apply(many(unique, *args, *zip(xs, ls), (v, lv), (a, lt_trans(la, lv))), e, value, f)
        return reject(H(eq, la), -test)
    no = wrap_ex(hyp(test), xs, other)
    # Discharge the positive assumption by contradiction.
    no = prove_by_contra(test, hyp(test), no)
    cert = pair(yes, intro_all([(a, v)], no))
    assert cert.f == D0.chosen(X.v, v)
    return cert


def prepare():
    global cells, gridlaw, restriction, unique, chart, Y, I
    family, restriction = split(hyp(model))
    cells, gridlaw = split(family)
    Y, I = packed_vectors()
    chart = split(apply(at(reuse.copy('array32'), n, s), PP.field0, PP.ps, PP.side), 4)
    unique = point_uniqueness()


def close(p):
    p = cut(refl(q), p)
    return gens(par, intros([*hyps, model], p))


def predecessor():
    i, j = vs(1332, 2)

    def ex(i):
        return Bex(j, i, EQ(i, suc(j)))

    def any_(i):
        return OR(EQ(i, W.Z), ex(i))
    initial = Fact(any_(W.Z), frozenset(), line('or', line('w', refl(W.Z).n, ex(W.Z)), EQ(W.Z, W.Z), ex(W.Z)))
    step = give(ex(suc(i)), i, at(D.gt, i), refl(suc(i)))
    nxt = Fact(any_(suc(i)), step.ctx, line('or', line('w', step.n, EQ(suc(i), W.Z)), EQ(suc(i), W.Z), step.f))
    return at(induction(i, any_(i), initial, nxt), d)


def constant(p, lp, v, lv, a, la, path, read):
    # At zero the multiplication at the final Horner step vanishes.
    begin, edges = split(path)
    i, b, c, u, w, r = vs(1333, 6)

    def finish(lb, lc, ab, bc, eq):
        same = apply(many(G.single, (a, la), (d, G.lt_d), (v, lv), (b, lb)), read, ab)
        return rw(flip(trans(same, eq)), lambda t: bl.read(p, d, t), bc)

    def base(e):
        def row(lb, lc, body):
            ab, bc, eq = split(body, 3)
            return finish(lb, lc, rw(flip(e), lambda k: bl.read(a, k, b), ab),
                                rw(flip(e), lambda k: bl.read(p, k, c), bc), eq)
        return wrap_ex(begin, [b, c], row)

    def next_(li, e):
        def row(lb, lc, lu, lw, lr, body):
            ab, bc, _, prod, plus, last = split(body, 6)

            def rem(ls, g):
                swap = apply(many(op['*c'], (zero, PP.pq), (u, lu), (w, lw), (i0, ls)), prod, g)
                z = use(many(op['*0'], (u, lu), (i0, ls)), g)
                add0 = rw(trans(swap, z), lambda a: FF.graph(q, '+', c, a, r), plus)
                plus0 = use(many(op['+0'], (c, lc), (r, lr)), add0)
                return finish(lb, lc, rw(flip(e), lambda k: bl.read(a, k, b), ab),
                                     rw(flip(e), lambda k: bl.read(p, k, c), bc), trans(last, plus0))
            i0 = V(1340)
            return get(many(op['*t'], (u, lu), (zero, PP.pq)), i0, rem)
        return wrap_ex(inst(edges, i, li), [b, c, u, w, r], row)
    z = predecessor()
    left0, right0 = W.expr[z.f][1:]
    return cases(z, base(hyp(left0)), get(hyp(right0), i, next_))


def along(t, lt):
    # Use one pool per coordinate so that equations remain local.
    outputs, proofs, entries, pools = [], [], [], []
    for k, (y, a, b) in enumerate(groups):
        scope = alg.Pool(q, op, [(t, lt), *steps[3 * k:3 * k + 3]], start=1350 + 4 * k)
        h = FF.times(t, b)
        g = FF.plus(a, h)
        f = FF.times(t, g)
        value = FF.plus(y, f)
        facts = [scope.graph(z) for z in [h, g, f, value]]
        args = scope.args(h, g, f, value)
        x, lx = args[-1]
        if t == zero:
            eq = scope.eq(value, y)
            x, lx = y, lq[k]
        else:
            eq = refl(x)
            obs = leaf.curve(y, a, b, jj, x)
            entries.append(intro_exists(obs, args[:3], pack(*facts)))
        # The tensor uses an explicit last output and a final equality.
        names = vs(2600, 4)
        l, m, o, r = names
        body = conj(FF.graph(q, '*', t, b, l), FF.graph(q, '+', a, l, m), FF.graph(q, '*', t, m, o),
                  FF.graph(q, '+', y, o, r), EQ(r, x))
        part = intro_exists(PP.exists_([(z, q) for z in names], body), args, pack(*facts, eq))
        if t == zero:
            part = scope.finish(part)
        proofs.append(part)
        pools.append(scope)
        outputs.append((x, lx))
    return outputs, pack(*proofs), entries, pools


def constant_bit(p, lp, along_all):
    v, u, a = vs(1501, 3)
    args, path, _, _ = along(zero, PP.pq)
    value = at(proj(many(cells, *args), 0), zero)
    hit = at(many(gridlaw, *zip(ys, ly)), zero)
    addr = at(law(), s)

    def found(lv, graph0):
        positive, negative = split(use(inst(hit, v, lv), graph0))
        positive = rw(addr, lambda y: IF(grid(y), EQ(v, W.O)), positive)
        negative = rw(addr, lambda y: IF(-grid(y), EQ(v, W.Z)), negative)
        out = apply(many(along_all, (zero, PP.pq), *args, (v, lv)), path, graph0)

        def poly(lu, info):
            eval0, same = split(info)

            def got(la, raw):
                tr, rd = split(raw)
                coeff = constant(p, lp, u, lu, a, la, tr, rd)
                bit0 = grid(Y.v)
                yes = rw(trans(same, use(positive, hyp(bit0))), lambda t: bl.read(p, d, t), coeff)
                no = trans(same, use(negative, hyp(-bit0)))
                one = apply(many(G.single, (p, lp), (d, G.lt_d), (u, lu), (W.O, op['size'])), coeff, hyp(G.starts(p)))
                fail = L(combine(flip(no), one), pa(6))
                return pair(intro(bit0, yes), intro(G.starts(p), prove_by_contra(-bit0, fail, pa(15, W.O))))
            return get(eval0, a, got)
        return get(out, u, poly)
    return get(value, v, found)


def firstcase():
    global leaf, jj
    leaf = C.a
    while isinstance(leaf, PP.Square):
        leaf = leaf.old
    jj = V(1512)
    exists = at(many(restriction, *steps), zero)
    p = V(1520)

    def got(lp, along_all):
        first = constant_bit(p, lp, along_all)
        target = Bex(p, K, first.f)
        return give(target, p, lp, first)
    case = get(exists, p, got)
    box = [(z, s if z in ys else q) for z, _ in steps]
    return intro_all(box, case)


def hits(a, Y, I, X, entries, lt):
    if isinstance(a, PP.Scalar):
        reg = a.regular(jj, X.v, I.part.xs[1], lt, entries[0])
        return a.include(Y.v, I.part, jj, X.v, reg)
    k = len(entries) // 2
    left0 = hits(a.old, Y.kids[0], I.kids[0], X.kids[0], entries[:k], lt)
    right0 = hits(a.old, Y.kids[1], I.kids[1], X.kids[1], entries[k:], lt)
    return a.include(Y.part, I.part, jj, X.part, left0, right0)


def anchored(z, b, lb, X, v, lv, eq, chosen):
    obs = intro_exists(D0.label(z, v), [X.arg(), (b, lb)], pair(eq, chosen))
    u, a, b1 = vs(1506, 3)
    test = D0.label(z, u)
    lu = hyp(LT(u, v))

    def other(la, lb1, body):
        e, found = split(body)
        before = PP.Parts(z, C.rad, C.a.pr, (a, b1), (la, lb1), e)
        after = PP.Parts(z, C.rad, C.a.pr, (X.v, b), (X.lt, lb), eq)
        same = before.same(after)[0]
        claimed = rw(same, lambda x: D0.chosen(x, u), found)
        eq0 = D0.same_value(X.v, u, v, claimed, chosen)
        return L(eq0, lu)
    no = prove_by_contra(test, wrap_ex(hyp(test), [a, b1], other), pa(15, v))
    out = pair(obs, intro_all([(V(3990), v)], inst(intro_all([(u, v)], no), V(3990), hyp(LT(V(3990), v)))))
    assert out.f == G.anchor(z, v)
    return out


def certify(p, lp, along_all):
    z = V(3994)
    t = suc(jj)
    lj = hyp(LT(jj, n))
    lt = add_lt(lj, W.O)
    args, path, entries, pools = along(t, lt)
    X = vector(C.a, [Tree(*z) for z in args], 'pr')
    forward = hits(C.a, Y, I, X, entries, lj)
    value = at(proj(many(cells, *args), 0), zero)
    v, u, c, a, b = vs(1514, 5)
    inc = incident(Y.v, I.v, z, jj)

    def found(lv, graph0):
        chosen = chosen_at(X, args, v, lv, graph0)
        out = apply(many(along_all, (t, lt), *args, (v, lv)), path, graph0)

        def poly(lu, info):
            eval0, same = split(info)

            def got(lc, raw):
                tr, rd = split(raw)
                digit = rw(same, lambda u: bl.read(c, d, u), rd)

                def point(la, lb, body):
                    code, cell, extra = split(body, 3)
                    unique_x = apply(many(chart[1], Y.arg(), (jj, lt_trans(lj, at(D.gt, n))), I.arg(),
                                        (a, la), X.arg()), cell, forward)
                    eq = rw(unique_x, lambda x: EQ(z, PP.write_pair(C.rad, x, b)), code)
                    anchor0 = anchored(z, b, lb, X, v, lv, eq, chosen)
                    return intro_exists(G.valid(z, jj, p), [(c, lc), (v, lv)], pack(tr, digit, anchor0))
                return wrap_ex(hyp(inc), [a, b], point)
            return get(eval0, c, got)
        return get(out, u, poly)
    result = get(value, v, found)
    for pool in reversed(pools):
        result = pool.finish(result)
    return intro_all([(jj, n), (z, C.m)], intro(inc, result))


def restricted(y, r):
    p = V(3705)
    return Bex(p, K, G.real(y, r, p))


def bundled():
    global leaf, jj
    leaf = C.a
    while isinstance(leaf, PP.Square):
        leaf = leaf.old
    jj = V(3993)
    exists = at(many(restriction, *steps), zero)
    p = V(1520)

    def got(lp, along_all):
        startbit = constant_bit(p, lp, along_all)
        match = certify(p, lp, along_all)
        return give(restricted(Y.v, I.v), p, lp, pack(*split(startbit), match))
    case = get(exists, p, got)
    box = [(z, s if z in ys else q) for z, _ in steps]
    return intro_all(box, case)


def all_locations():
    rule = bundled()
    y, r = V(555), V(558)
    nums = iter(vs(1560, 200))

    def got(lys, ey):
        def got2(lis, ei):
            names = []
            for j, u in enumerate(lys):
                names.extend([u, *lis[2 * j:2 * j + 2]])
            pr = many(rule, *[(D.data(l)[0], l) for l in names])
            pr = rw(flip(ey), lambda z: restricted(z, D.data(ei)[1]), pr)
            return rw(flip(ei), lambda z: restricted(y, z), pr)
        return decompose(C.a, 'pm', r, hyp(LT(r, C.m)), nums, got2)
    result = decompose(C.a, 'py', y, hyp(LT(y, C.a.Y)), nums, got)
    return intro_all([(y, C.a.Y), (r, C.m)], result)


if __name__ == '__main__':
    start(sys.argv[1])
    prepare()
    W.finish(close(all_locations()))
