"""Count agreements of the actual Hadamard success bits of distinct words."""
import genuine as G, parity as Y, signs as Z, field as FF, product as PP
from selected import *
from genuine import A0, F
from batch import point


def symbols():
    global h, q, n, bank, d, p, w, c, y, r, j, t, k, l, configs, lp, lw, lh, half, small, parity, neq
    G.init()
    q, n, bank, d = G.q, G.n, G.bank, G.d
    y, r, p, w, c = map(V, [555, 558, 509, 510, 4010])
    j, t, k, l = vs(1215, 4)
    lp, lw = map(hyp, [LT(p, bank), LT(w, bank)])
    half = hyp(EQ(twice(c), q))
    lh = hyp(LT(c, q))
    small = weak_lt(lh)
    parity = hyp(Y.parity(q))
    neq = hyp(-A0.pre(suc(d), p, w))
    configs = [C.P0.field0.f, *G.side, G.conditions[0], G.conditions[2], G.conditions[3], G.lt_d.f,
             parity.f, lh.f, half.f, lp.f, lw.f, neq.f]


def start():
    global exist, det, correspond, ops, total
    symbols()
    premise = apply(at(reuse.copy('horner'), *G.old), *map(hyp, G.conditions), C.P0.field0)
    tape, exist, det = split(premise, 3)
    total = split(tape, 4)[3]
    test = apply(at(reuse.copy('signs'), q, c), C.P0.field0, parity, lh, half)
    correspond = proj(proj(test, 1), 0)
    ops = FF.prior(q, C.P0.field0)


def eval_(p, j, u):
    a = V(4011)
    return Bex(a, bank, AND(A0.trace(p, suc(j), a, d), bl.read(a, d, u)))


def product(u, t, a):
    return FF.graph(q, '*', u, t, a)


def positive(p, i):
    b, s, u, a = vs(4012, 4)
    return PP.exists_([(b, n), (s, q), (u, q), (a, q)], conj(EQ(i, point(q, b, s)), eval_(p, b, u),
                                                  product(u, s, a), smooth.even(a)))


def bit(y, r, i, p):
    return Y.iff(tagged(34, y, r, i), positive(p, i))


def flag(j):
    return F.agree(p, w, suc(j), d)


def tie(j, t, k):
    u, v = vs(4016, 2)
    return Bex(u, q, Bex(v, q, conj(eval_(p, j, u), eval_(w, j, v), Z.linear(q, u, v, t, twice(k)))))


def qarg(t):
    return t, hyp(LT(t, q))


def lt_q(j, lj):
    return add_lt(lj, W.O)


def read_value(p, lp, j, lj, u, fn):
    a = V(4018)
    trace = inst(many(exist, (p, lp), (suc(j), lt_q(j, lj))), d, G.lt_d)

    def got(la, path):
        def read(lu, val):
            E = give(eval_(p, j, u), a, la, pair(path, val))
            return fn(lu, E)
        return get(many(total, (a, la), (d, G.lt_d)), u, read)
    return get(trace, a, got)


def read_pair(j, lj, u, v, fn):
    # The first evaluation stays local while the second one is opened.
    def first(lu, pa_):
        def second(lv, pb):
            return fn(lu, pa_, lv, pb)
        a = V(4019)
        trace = inst(many(exist, (w, lw), (suc(j), lt_q(j, lj))), d, G.lt_d)

        def got(la, path):
            return get(many(total, (a, la), (d, G.lt_d)), v, lambda lv, val:
                   second(lv, give(eval_(w, j, v), a, la, pair(path, val))))
        return get(trace, a, got)
    return read_value(p, lp, j, lj, u, first)


def equal_value(p, lp, j, lj, x, lx, ex, z, lz, ez):
    a, b, u, v = vs(4020, 4)

    def first(la, pa_):
        def second(lb, pb):
            ta, da = split(pa_)
            tb, db = split(pb)
            equal = apply(many(det, (p, lp), (suc(j), lt_q(j, lj)), (d, G.lt_d), (a, la), (b, lb)), ta, tb)

            def same(lu, lv, pair0):
                ua, vb, e = split(pair0, 3)

                def fix(code, lc, out, lo, found, lf, dc, rc):
                    return apply(many(G.single, (code, lc), (d, G.lt_d), (out, lo), (found, lf)), dc, rc)
                return combine(fix(a, la, x, lx, u, lu, da, ua), e, flip(fix(b, lb, z, lz, v, lv, db, vb)))
            return wrap_ex(inst(equal, d, at(D.gt, d)), [u, v], same)
        return get(ez, b, second)
    return get(ex, a, first)


def different(j, missing, u, lu, eu, v, lv, ev):
    a, b = vs(4020, 2)

    def first(la, pa_):
        def second(lb, pb):
            ta, da = split(pa_)
            tb, db = split(pb)
            same = intro_exists(A0.eq(d, a, b), [(u, lu), (v, lv)], pack(da, db, hyp(EQ(u, v))))
            return intro_exists(flag(j), [(a, la), (b, lb)], pack(ta, tb, same))
        return get(ev, b, second)
    return prove_by_contra(EQ(u, v), get(eu, a, first), missing)


def signof(p, lp, j, lj, t, lt, u, lu, eu, a, la, mul0):
    i = point(q, j, t)
    pos = positive(p, i)
    yes = intro_exists(pos, [(j, lj), (t, lt), (u, lu), (a, la)], pack(refl(i), eu, mul0, hyp(smooth.even(a))))
    b, s, x, z = vs(4024, 4)

    def read(lb, ls, lx, lz, data):
        rule, val, prod, even = split(data, 4)
        own = PP.Parts(i, q, C.P0.pq, (s, b), (ls, lb), rule)
        other = PP.Parts(i, q, C.P0.pq, (t, j), (lt, lj), refl(i))
        st, bj = own.same(other)
        same = equal_value(p, lp, j, lj, x, lx, rw(bj, lambda b: eval_(p, b, x), val), u, lu, eu)
        adjusted = rw(st, lambda t: product(u, t, z), rw(same, lambda u: product(u, s, z), prod))
        eq0 = apply(many(ops['*u'], (u, lu), (t, lt), (z, lz), (a, la)), adjusted, mul0)
        return rw(eq0, smooth.even, even)
    no = wrap_ex(hyp(pos), [b, s, x, z], read)
    return pair(intro(pos, no), intro(smooth.even(a), yes))


def cancel_prediction(pred, a, b, agreement):
    # Remove the common predicted sign from an equality of two success bits.
    def forward(h):
        def translate(a):
            f = Y.iff(pred, a)
            return pair(intro(f, use(proj(hyp(f), 0), h)),
                        intro(a, pair(intro(pred, hyp(a)), intro(a, h))))
        return Y.compose(Y.compose(Y.symmetry(translate(a)), agreement), translate(b))

    def reverse(h):
        def translate(a):
            f = Y.iff(pred, a)
            neg = prove_by_contra(a, use(proj(hyp(f), 1), hyp(a)), h)
            return pair(intro(f, neg), intro(-a, pair(otherwise(pred, a), otherwise(a, pred))))
        direct = Y.compose(Y.compose(Y.symmetry(translate(a)), agreement), translate(b))

        def inv(x, y, tr):
            return intro(x, prove_by_contra(-y, hyp(x), use(tr, hyp(-y))))
        return pair(inv(a, b, proj(direct, 1)), inv(b, a, proj(direct, 0)))
    return by_cases(pred, forward, reverse)


def construct():
    i = point(q, j, t)
    neg = -flag(j)
    lj, lt, missing = map(hyp, [LT(j, n), LT(t, q), neg])
    agree = hyp(Y.iff(bit(y, r, i, w), bit(y, r, i, p)))
    sa = cancel_prediction(tagged(34, y, r, i), positive(w, i), positive(p, i), agree)
    u, v, a, b = vs(4028, 4)

    def got(lu, eu, lv, ev):
        neq = different(j, missing, u, lu, eu, v, lv, ev)
        bij = use(many(correspond, (u, lu), (v, lv)), neq)

        def products(la, m0, lb, m1):
            first = signof(p, lp, j, lj, t, lt, u, lu, eu, a, la, m0)
            last = signof(w, lw, j, lj, t, lt, v, lv, ev, b, lb, m1)
            aligned = Y.compose(Y.compose(Y.symmetry(first), Y.symmetry(sa)), last)
            match = intro_exists(Z.match(q, u, v, t), [(a, la), (b, lb)], pack(m0, m1, aligned))
            targets = use(proj(inst(proj(bij, 0), t, lt), 0), match)

            def target(lk, linear):
                link = intro_exists(tie(j, t, k), [(u, lu), (v, lv)], pack(eu, ev, linear))
                z = V(1919)
                return give(Bex(z, c, AND(neg, tie(j, t, z))), k, lk, pair(missing, link))
            return get(targets, k, target)
        return get(many(ops['*t'], (u, lu), (t, lt)), a, lambda la, m0:
                get(many(ops['*t'], (v, lv), (t, lt)), b, lambda lb, m1: products(la, m0, lb, m1)))
    achieved = read_pair(j, lj, u, v, got)
    return intro_all([(j, n), (t, q)], intros([neg, agree.f], achieved))


def injective():
    a = V(1219)
    lj, lt, la, lk = map(hyp, [LT(j, n), LT(t, q), LT(a, q), LT(k, c)])
    f, g = map(hyp, [AND(-flag(j), tie(j, s, k)) for s in (t, a)])
    u, v, x, z = vs(4028, 4)

    def left0(lu, lv, data):
        eu, ev, linear = split(data, 3)
        different0 = different(j, proj(f, 0), u, lu, eu, v, lv, ev)
        bij = use(many(correspond, (u, lu), (v, lv)), different0)
        one = proj(inst(proj(proj(bij, 1), 0), k, lk), 1)

        def right0(lx, lz, info):
            ex, ez, last = split(info, 3)
            e0 = equal_value(p, lp, j, lj, x, lx, ex, u, lu, eu)
            e1 = equal_value(w, lw, j, lj, z, lz, ez, v, lv, ev)
            matched = rw(e1, lambda z: Z.linear(q, u, z, a, twice(k)),
                       rw(e0, lambda x: Z.linear(q, x, z, a, twice(k)), last))
            return apply(many(one, (t, lt), (a, la)), linear, matched)
        return wrap_ex(proj(g, 1), [x, z], right0)
    done = wrap_ex(proj(f, 1), [u, v], left0)
    return intro_all([(j, n), (k, c), (t, q), (a, q)], intros([f.f, g.f], done))


def count():
    def insert(a, b):
        if b != W.Z:
            return R(a, b)
        try:
            key, args = parts(a)
        except (ValueError, AssertionError, IndexError):
            return R(a, b)
        return flag(*args) if key == 11 else R(a, b)
    actual = apply(at(expand.copy('counted', insert), *G.old), *map(hyp, G.conditions), C.P0.field0)
    result = apply(at(actual, *G.physical), *G.size)
    u = V(1016)
    same = intro_all([(u, n)], intro(flag(u), hyp(flag(u))))
    bound = apply(many(result, (d, G.lt_d), (p, lp), (w, lw)), neq, same)
    l = V(2600)
    return gen(l, intro(LT(l, G.Pass.B), inst(bound, l, hyp(LT(l, G.Pass.B)))))


def build():
    start()
    send = construct()
    one = injective()
    bound = count()

    def insert(a, b):
        if b != W.Z:
            return R(a, b)
        try:
            key, args = parts(a)
        except (ValueError, AssertionError, IndexError):
            return R(a, b)
        if key == 43:
            return flag(*args)
        if key == 42:
            return tie(*args)
        if key in (40, 41):
            return bit(y, r, *args, w if key == 40 else p)
        return R(a, b)
    args = G.physical + [n, q, c, d]
    hs, result = guards_of(at(expand.copy('batch', insert), *args))
    assert len(hs) == 23
    facts = [*G.proofs, G.size[4], C.P0.pq, half, small]
    cmp = bounds(q, n, proj(C.P0.field0, 0))

    def clear(t):
        val = W.sub(t, c, q)
        if val == t:
            return pa(15, t)
        if t == c:
            return small
        _, a, b = W.expr[t]
        return prod_bound(clear(a), clear(b))
    for f in hs[8:20]:
        a, b = W.expr[abs(f)][1:]
        t = a if f > 0 else b
        high = span.up(q, 8) if f > 0 else C.m
        paid = le_le(clear(t), cmp(W.sub(t, c, q), high))
        facts.append(le_lt(paid, at(D.gt, high)) if f > 0 else paid)
    for idx, pr in enumerate([*facts, send, one, bound]):
        assert pr.f == hs[idx], (idx, show(pr.f, 9), show(hs[idx], 9))
        result = cut(pr, result)
    return gens([*G.params, c, y, r, p, w], intros(configs, cut(refl(q), result)))


if __name__ == '__main__':
    C.init0(sys.argv[1], 5)
    W.finish(build())
