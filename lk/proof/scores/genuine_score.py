"""Supply the point scores and compute predictions at the actual curve entries."""
from selected import *
import offdiag as O, genuine as G, parity as Y, product as PP
from batch import point


def answer(x, v):
    return R(address(36, [x]), v)


def chosen(x, v):
    a = V(4060)
    return AND(answer(x, v), Ball(a, v, -answer(x, a)))


def label(z, v):
    x, b = vs(4061, 2)
    return Bex(x, C.rad, Bex(b, C.rad, AND(EQ(z, add(mul(C.rad, b), x)), chosen(x, v))))


def ask(x, t):
    return tagged(35, x, t)


def predicted(y, i, k):
    j, t, x = vs(4063, 3)
    return PP.exists_([(j, n), (t, q), (x, C.rad)], conj(EQ(k, point(q, j, t)), C.a.hit(y, i, j, x), ask(x, t)))


def success(y, i, k, p):
    return Y.iff(predicted(y, i, k), O.positive(p, k))


def exact(x, t):
    v, a = vs(4066, 2)
    return Bex(v, q, Bex(a, q, conj(chosen(x, v), O.product(v, t, a), smooth.even(a))))


def attempt(x, t):
    return Y.iff(ask(x, t), exact(x, t))


def mass(x, v):
    t, z, u = map(V, [3935, 3938, 3939])
    test = attempt(x, t)
    g = clamp(test, u, EQ(u, W.O))
    wt = clamp(LT(t, q), z, Ball(u, B, IF(g, EQ(z, twice(u)))))
    return W.syntax('S', *G.Pass.storage, q, q, v, t, z, wt)


def init():
    global n, q, d, bank, B, y, i, p, ly, li, lp, chart, required, less, cmp, args, fields
    O.symbols()
    laws = apply(at(reuse.copy("horner"), *G.old), *map(hyp, G.conditions), C.P0.field0)
    O.det = split(laws, 3)[2]
    O.ops = O.FF.prior(G.q, C.P0.field0)
    n, q, d, bank, B = G.n, G.q, G.d, G.bank, G.Pass.B
    y, i, p = map(V, [555, 506, 3703])
    ly, li, lp = map(hyp, [LT(y, C.a.Y), LT(i, C.m), LT(p, bank)])
    C.B = B
    C.weight = mass
    G.label = label
    G.Pass.signal = success
    fields = [C.P0.field0, C.P0.ps, C.P0.side]
    chart = split(apply(at(reuse.copy('array32'), n, C.s), *fields), 4)
    required = [f.f for f in fields] + G.side + [G.conditions[0], G.conditions[2], G.conditions[3], G.lt_d.f]
    cmp = bounds(q, n, proj(C.P0.field0, 0))
    less = lambda t: le_lt(cmp(t, span.up(q, 8)), at(D.gt, span.up(q, 8)))
    args = G.physical + [n, q, C.rad, C.d]


def substitute(a, b):
    try:
        key, xs = parts(a)
    except (ValueError, AssertionError, IndexError):
        return R(a, b)
    if key == 3:
        return C.entry(y, i, *xs, b)
    if key == 50:
        return success(y, i, *xs, p)
    if key == 51:
        return attempt(*xs)
    return R(a, b)


def weights():
    obj = at(expand.copy('weights', substitute), *args)
    result = apply(obj, *G.proofs, G.size[4], cmp(q, C.m), less(mul(q, twice(W.O))))
    x = V(1550)
    return [gen(x, at(a, x)) for a in split(result, 3)]


def entry_facts(masses):
    room = less(mul(C.rad, twice(q)))
    temp = [None] * 45
    temp[5] = G.proofs[2].f
    temp[40:43] = [m.f for m in masses]
    temp[44] = room.f
    data = C.row_values(temp, chart)

    def use_each(a):
        u = V(1550)
        f = gen(u, at(inst(a, y, ly), i, u))
        for pr in [*G.proofs, *masses, room]:
            f = cut(pr, f)
        return f
    return [use_each(data[j]) for j in [16, 17, 18]]


def predicted_at(j, lj, t, lt, x, lx, hit):
    k = point(q, j, t)
    actual = predicted(y, i, k)
    b, s, v = vs(4068, 3)

    def read(lb, ls, lv, data):
        rule, val, guess = split(data, 3)
        f = PP.Parts(k, q, C.P0.pq, (s, b), (ls, lb), rule)
        g = PP.Parts(k, q, C.P0.pq, (t, j), (lt, lj), refl(k))
        st, bj = f.same(g)
        pt = rw(bj, lambda j: C.a.hit(y, i, j, v), val)
        same = apply(many(chart[1], (y, ly), (j, lt_trans(lj, at(D.gt, n))), (i, li), (v, lv), (x, lx)), pt, hit)
        return rw(st, lambda t: ask(x, t), rw(same, lambda x: ask(x, s), guess))
    f = wrap_ex(hyp(actual), [b, s, v], read)
    g = intro_exists(actual, [(j, lj), (t, lt), (x, lx)], pack(refl(k), hit, hyp(ask(x, t))))
    return pair(intro(actual, f), intro(ask(x, t), g))


def same_value(x, u, v, a, b):
    p, l = split(a)
    z, r = split(b)
    return tri(u, v, lambda h: absurd(p, inst(r, u, h), EQ(u, v)), lambda e: e,
                   lambda h: absurd(z, inst(l, v, h), EQ(u, v)))


def symbol(x, t, lt, v, lv, value, a, la, prod):
    u, b = vs(4071, 2)

    def other(lu, lb, data):
        actual, rule, even = split(data, 3)
        same = same_value(x, u, v, actual, value)
        eqn = apply(many(O.ops['*u'], (v, lv), (t, lt), (b, lb), (a, la)),
                  rw(same, lambda v: O.product(v, t, b), rule), prod)
        return rw(eqn, smooth.even, even)
    left0 = wrap_ex(hyp(exact(x, t)), [u, b], other)
    right0 = intro_exists(exact(x, t), [(v, lv), (a, la)], pack(value, prod, hyp(smooth.even(a))))
    return pair(intro(exact(x, t), left0), intro(smooth.even(a), right0))


def equivalent(a, b, move0, move1):
    def forward(h):
        return Y.compose(Y.compose(Y.symmetry(move0), h), move1)

    def reverse(h):
        return Y.compose(Y.compose(move0, h), Y.symmetry(move1))
    return pair(intro(a, forward(hyp(a))), intro(b, reverse(hyp(b))))


def line(j, lj, x, lx, hit, t, lt):
    # Use the extra column to complete the particular anchor at j.
    b, trace, v, a, u, b1 = vs(4073, 6)
    real = hyp(G.real(y, i, p))
    match = split(real, 3)[2]
    extra = many(chart[0], (y, ly), (n, at(D.gt, n)), (i, li))

    def complete(lb, at_n):
        packed = PP.assemble(C.a.pr, lx, lb)
        z = packed.v
        fits = PP.packed(C.a.pr, lx, lb)
        row = intro_exists(incident(y, i, z, j), [(x, lx), (b, lb)], pack(refl(z), hit, at_n))
        cert = use(many(match, (j, lj), (z, fits)), row)

        def polynomial(ltr, lv, data):
            path, digit, anchor = split(data, 3)

            def ref(lu, lb1, body):
                code, found = split(body)
                alt = PP.Parts(z, C.rad, C.a.pr, (u, b1), (lu, lb1), code)
                same = alt.same(packed)[0]
                return rw(same, lambda x: chosen(x, v), found)
            value = wrap_ex(proj(anchor, 0), [u, b1], ref)
            observed = give(O.eval_(p, j, v), trace, ltr, pair(path, digit))

            def mult(la, prod):
                first = O.signof(p, lp, j, lj, t, lt, v, lv, observed, a, la, prod)
                last = symbol(x, t, lt, v, lv, value, a, la, prod)
                bits = Y.compose(first, Y.symmetry(last))
                pred = predicted_at(j, lj, t, lt, x, lx, hit)
                return equivalent(success(y, i, point(q, j, t), p), attempt(x, t), pred, bits)
            return get(many(O.ops['*t'], (v, lv), (t, lt)), a, mult)
        return wrap_ex(cert, [trace, v], polynomial)
    return get(extra, b, complete)


def align(formula):
    j, t, x, v, z = vs(1255, 5)
    lj, lt, lv = map(hyp, [LT(j, n), LT(t, q), LT(v, B)])
    raw = hyp(C.entry(y, i, j, v))
    reads = use(proj(raw, 0), pair(li, lt_trans(lj, at(D.gt, n))))
    goal = use(many(hyp(formula), (j, lj), (v, lv)), raw).f

    def got(lx, lz, data):
        hit, watched, rule = split(data, 3)
        same = intro_all([(t, q)], line(j, lj, x, lx, hit, t, lt))
        return intro_exists(goal, [(x, lx), (z, lz)], pack(watched, rule, same))
    return intro_all([(j, n), (v, B)], intro(raw.f, wrap_ex(reads, [x, z], got)))


def score(masses):
    table = entry_facts(masses)
    formula = at(expand.copy('scorecore', substitute), *args)
    hs, pr = guards_of(formula)
    assert len(hs) == 19
    facts = [*G.proofs, G.size[4], C.P0.pq, C.a.pr, *table]
    for f in hs[10:18]:
        a, b = W.expr[abs(f)][1:]
        facts.append(less(a) if f > 0 else cmp(b, C.m))
    facts.append(align(hs[18]))
    for j, f in enumerate(facts):
        assert f.f == hs[j], (j, show(f.f, 7), show(hs[j], 7))
        pr = cut(f, pr)
    v, l, w = map(V, [4080, 3970, 3971])
    limit = mul(suc(C.d), mul(n, C.scale))
    enough = hyp(LE(limit, mul(C.d, v)))
    lv = hyp(LT(v, B))
    partial = inst(pr, v, lv)
    row = hyp(-W.expr[partial.f][1])
    ll, lw = map(hyp, [LT(l, B), LT(w, B)])
    core = inst(use(partial, row), l, ll)
    low = hyp(-W.expr[core.f][1])
    passed = inst(use(core, low), w, lw)
    high = hyp(-W.expr[passed.f][1])
    result = apply(passed, high, enough)
    predicate = gen(l, intros([ll.f, low.f], gen(w, intros([lw.f, high.f], result))))
    assert predicate.f == G.Pass.criterion(y, i, p)
    real = G.real(y, i, p)
    out = gen(v, intros([lv.f, row.f], intro_all([(p, bank)], intros([real, enough.f], predicate))))
    return intro_all([(y, C.a.Y), (i, C.m)], gen(V(2601), at(out, V(2601))))


def build():
    init()
    masses = weights()
    data = score(masses)
    return gens(G.params, intros(required, cut(refl(q), pack(*masses, data))))


if __name__ == '__main__':
    C.init0(sys.argv[1], 5)
    W.finish(build())
