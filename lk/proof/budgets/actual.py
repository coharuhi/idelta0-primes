"""Realize bounded prefix tables by concrete tape formulas and LK proofs."""
from wide_depth import WIDE_DEPTH
from sums import *
import sums as S, ranks, smooth, blocks as bl, reuse
from row import many


def clamp(n, v, f):
    return AND(IF(n, f), IF(-n, EQ(v, W.Z)))


def prod_bound(a, b):
    return le_le(
        left(pa(12, D.data(b)[1], D.data(a)[1]), right(pa(12, D.data(b)[1], D.data(a)[0]), P.scale(D.data(b)[1], a))),
        P.scale(D.data(a)[0], b))


def all_inputs(n):
    return vs(1550, n)


def maximum(t):
    if t.op == 'at':
        return S.actual.bounds[t.parts[0]]
    if t.op == 'n':
        return t.parts[0]
    return W.syntax(t.op, *map(maximum, t.parts))


def upper(t, e):
    if t.op == 'at':
        tab, args = t.parts
        return apply(inst(at(S.actual.limits[tab], *args), e(t), e.proof(t)[0]), e.proof(t)[1])
    if t.op == 'n':
        return pa(15, t.parts[0])
    x, y = t.parts
    return (plus_bounds if t.op == '+' else prod_bound)(upper(x, e), upper(y, e))


def truth(a):
    return fact(OR(a, -a), line('or', identity(a), a, -a))


def decide(a, p, q):
    return cases(truth(a), p, q)


def otherwise(c, f):
    return intro(c, absurd(hyp(c), hyp(-c), f))


def true_pair(c, d):
    return pair(intro(c.f, d), intro(-c.f, absurd(c, hyp(-c.f), EQ(D.data(d)[0], W.Z))))


def abstract(q, params):
    vs0 = all_inputs(len(params))
    return gens(vs0, at(gens(params, q), *vs0))


def read_unique(code, li, a, b, la, lb, ra, rb):
    z, lz = code
    i = D.data(li)[0]
    return apply(many(S.actual.single, (z, lz), (i, li), (a, la), (b, lb)), ra, rb)


def flip_table(tab, args, a, b, pa_, pb):
    return apply(many(at(S.actual.unique[tab], *args), (a, pa_[0]), (b, pb[0])), pa_[1], pb[1])


def equal_terms(t, e, f):
    if t.op == 'at':
        tab, args = t.parts
        return flip_table(tab, args, e(t), f(t), e.proof(t), f.proof(t))
    if t.op == 'n':
        return refl(t.parts[0])
    x, y = t.parts
    return eqop(equal_terms(x, e, f), equal_terms(y, e, f), add if t.op == '+' else mul)


class Actual:
    def __init__(self, bits=(), maxima=None, wide_sum=False):
        self.wide_sum = wide_sum
        self.graphs = {}
        self.totals = {}
        self.unique = {}
        self.limits = {}
        self.bounds = {}
        self.bits = bits
        self.maxima = maxima or {}
        self.assumptions = {}
        self.H = V(480)
        self.U = V(481)
        self.m = V(482)
        self.B = S.cap
        self.K = mul(self.B, self.U)
        self.Z, self.O = W.Z, W.O
        import span
        self.real, self.big = vs(451, 2)
        smooth.Z, smooth.O = W.Z, W.O
        smooth.a, smooth.c, smooth.k = vs(240, 3)
        ranks.Z, ranks.O = W.Z, W.O
        a, b, c, d = span.frame(self.real, self.big, self.U, self.m)
        depth = WIDE_DEPTH if wide_sum else 17
        P = span.up(self.real, depth)
        requirements = [AND(LT(W.Z, self.real), a), AND(b, LT(W.O, self.big)),
                      AND(LT(W.Z, self.B), c), conj(d, LE(self.H, P), LT(mul(P, self.B), self.big))]
        tx = [assume('storage ' + str(j), f) for j, f in enumerate(requirements)]
        self.ph, m = split(tx[0])
        base, big = split(tx[1])
        self.pos, dy = split(tx[2])
        end, self.wide, self.room = split(tx[3], 3)
        self.req = [m, base, dy, end, big]
        self.large = assume('two digits', LT(W.O, self.B))
        ph = self.ph
        for _ in range(depth):
            ph = span.pos2(ph)
        self.into = le_lt(D.factor(ph, self.B), self.room)
        self.power = P
        S.actual = self

    def close(self, params, p):
        return gens([self.real, self.big, self.H, self.B, self.U, self.m, *params], intros(S.conditions, p))

    def guard(self, label, f):
        if f not in self.assumptions:
            self.assumptions[f] = assume(label, f)
        return self.assumptions[f]

    def leaf(self, tab):
        if tab.name in self.bits:
            self.bit(tab)
        else:
            self.source(tab, self.maxima[tab.name])

    def source(self, tab, top):
        self.bounds[tab] = top
        self.totals[tab] = require_total(tab)
        args = all_inputs(tab.arity)
        v, w = vs(1570, 2)

        def read(x):
            return tab.graph(args, x)
        self.limits[tab] = assume(tab.name + ' bound', All(args, Ball(v, self.B, IF(read(v), LE(v, top)))))
        self.unique[tab] = assume(tab.name + ' single', All(args, Ball(v, self.B, Ball(w, self.B,
                              chain(read(v), read(w), EQ(v, w))))))

    def bit(self, tab):
        def test(args):
            if isinstance(self.bits, dict):
                return self.bits[tab.name](*args)
            return R(address(tab.tag, args), W.Z)
        self.graphs[tab] = lambda args, y: AND(IF(test(args), EQ(y, W.O)), IF(-test(args), EQ(y, W.Z)))
        self.bounds[tab] = W.O
        args = all_inputs(tab.arity)
        v, w = vs(1570, 2)
        y = V(1560)
        target = Bex(y, self.B, tab.graph(args, y))
        g = test(args)

        def found(i, a, l):
            return give(target, a, l, pair(intro(g, refl(a)) if i else otherwise(g, EQ(a, W.O)),
               otherwise(-g, EQ(a, W.Z)) if i else intro(-g, refl(a))))
        self.totals[tab] = gens(args, decide(g, found(True, W.O, self.large), found(False, W.Z, self.pos)))
        one, two = map(hyp, [tab.graph(args, v), tab.graph(args, w)])

        def value(d, j):
            return use(proj(d, j), hyp(g if j == 0 else -g))
        high = left(flip(value(one, 0)), pa(15, W.O))
        low = left(flip(value(one, 1)), pa(5, W.O))
        self.limits[tab] = gens(args, intro_all([(v, self.B)], intro(one.f, decide(g, high, low))))

        def agree(j):
            return trans(value(one, j), flip(value(two, j)))
        self.unique[tab] = gens(args, intro_all([(v, self.B), (w, self.B)],
                            intros([one.f, two.f], decide(g, agree(0), agree(1)))))

    def build(self, scan):
        return Tally(self, scan).run()


class Tally:
    def __init__(self, home, scan):
        self.h = home
        self.scan = scan
        self.tab = scan.table
        self.n = S.limits[scan.i]
        self.params = vs(1610, len(scan.params))
        self.B, self.K = home.B, home.K
        self.L = maximum(scan.weight)
        assert not any(scan.weight.dep(x) and W.masks[self.L] & W.masks[x] for x in [scan.i, *scan.params])
        self.bound = mul(self.n, self.L)
        self.ht = home.guard(scan.table.name + ' length', LE(self.n, home.H))
        self.cap = home.guard(scan.table.name + ' size', LT(self.bound, self.B))
        self.sym = vs(2950 + 24 * getattr(home, "binder", lambda t: t.tag)(scan.table), 24)
        self.tabname = scan.table.name
        home.graphs[self.tab] = lambda args, v: self.graph(args[:-1], args[-1], v)
        home.bounds[self.tab] = self.bound

    def change(self, a, args, k):
        keys = [self.scan.i, *self.scan.params]
        placeholders = vs(2040, len(keys))

        def sub0(a, p, v):
            return a.sub(p, v) if isinstance(a, T) else W.sub(a, p, v)
        for x, t in zip(keys, placeholders):
            a = sub0(a, x, t)
        for x, t in zip(placeholders, [k, *args]):
            a = sub0(a, x, t)
        return a

    def weight(self, args, k):
        return self.change(self.scan.weight, args, k)

    def universal(self, args, k, v, w):
        inputs = list(dict.fromkeys(leaves(self.scan.weight)))
        names = [(self.change(a, args, k), b) for a, b in zip(inputs, self.sym[5:])]
        assert len(names) == len(inputs)
        # Keep distinct occurrence slots if two argument terms coincide.
        env = Env([], list(zip(inputs, self.sym[5:])))
        value = self.change(env(self.scan.weight), args, k)
        formula = EQ(w, value)
        for a, b in reversed(names):
            tab, xs = a.parts
            formula = Ball(b, self.B, IF(tab.graph(xs, b), formula))
        return formula, names

    def point(self, args, i, v):
        return clamp(LT(i, self.n), v, self.universal(args, i, None, v)[0])

    def terms(self, args):
        h = self.h
        i, r = self.sym[1], self.sym[4]
        return h.real, h.big, h.U, h.m, self.n, i, r, self.point(args, i, r)

    def graph(self, args, t, v):
        a, b, c, d, n, i, r, f = self.terms(args)
        return W.syntax('G' if self.h.wide_sum else 'S', a, b, c, d, n, t, v, i, r, f)

    def value(self, e, i, yes):
        term = self.weight(self.params, i)
        v = e(term)
        body, views = self.universal(self.params, i, None, v)
        fact = equal_terms(term, e, Env([], views))
        for a, b in reversed(views):
            tab, xs = a.parts
            fact = gen(b, intros([LT(b, self.B), tab.graph(xs, b)], fact))
        assert fact.f == body
        return pair(intro(yes.f, fact), intro(-yes.f, absurd(yes, hyp(-yes.f), EQ(v, W.Z))))

    def evaluate(self, e, i, v, rd, li):
        proof = use(proj(rd, 0), li)
        for a, _ in self.universal(self.params, i, None, v)[1]:
            l, p = e.proof(a)
            proof = use(inst(proof, e(a), l), p)
        return proof

    def premises(self):
        h = self.h
        i, z, x, y = vs(3906, 4)
        g = lambda v: self.point(self.params, i, v)
        exist = Bex(z, h.big, g(z))
        li = hyp(LT(i, self.n))
        no = hyp(-li.f)
        e = Env([], [], 1800)
        t = self.weight(self.params, i)
        val = e(t)
        small = upper(t, e)
        pn = le_lt(pa(5, i), li)
        fit = le_lt(le_le(small, D.factor(pn, self.L)), self.cap)
        pos = give(exist, val, lt_trans(fit, h.into), self.value(e, i, li))
        neg = pair(otherwise(li.f, self.universal(self.params, i, None, W.Z)[0]), intro(no.f, refl(W.Z)))
        none = give(exist, W.Z, lt_trans(h.pos, h.into), neg)
        total = gen(i, decide(li.f, e.finish(pos), none))
        first, second = hyp(g(x)), hyp(g(y))
        a, b = [self.evaluate(e, i, v, f, li) for v, f in ((x, first), (y, second))]
        l, r = [use(proj(f, 1), no) for f in [first, second]]
        single = decide(li.f, e.finish(trans(a, flip(b))), trans(l, flip(r)))
        unique = gen(i, intro_all([(x, h.big), (y, h.big)], intros([first.f, second.f], single)))

        def bounded(cap):
            if cap == self.L:
                ok = e.finish(left(flip(a), small))
            else:
                ok = absurd(pn, hyp(-LT(W.Z, self.n)), LE(x, cap))
            bound = decide(li.f, ok, left(flip(l), pa(5, cap)))
            return gen(i, intro_all([(x, h.big)], intro(first.f, bound)))
        return total, bounded, unique

    def contract(self):
        if self.h.wide_sum:
            import wide_schema as schema
        else:
            import schema
        h = self.h
        tot, lim, uni = self.premises()
        a, b, c, d, N, i, r, f = self.terms(self.params)

        def run(k, low):
            args = a, b, c, d, N, k, i, r, f
            src = fact(schema.rule(W.syntax, W.sub, *args), W.line('wide' if h.wide_sum else 'sum', *args))
            enough = le_lt(P.scale(h.power, low), h.room)
            return apply(src, *h.req, tot, lim(k), uni, h.ph, enough, le_le(self.ht, h.wide))
        pos = hyp(LT(W.Z, N))
        poscase = run(self.L, weak_lt(le_lt(D.factor(pos, self.L), self.cap)))
        fail = run(W.Z, pa(5, h.B))
        eq0 = D.anti(hyp(-pos.f), pa(5, N))
        flat = combine(lift(eq0, lambda t: mul(t, self.L)), pa(12, W.Z, self.L), pa(9, self.L))
        old = trans(pa(9, N), flip(flat))
        # The sum graph has no cap parameter. Its only occurrence is the bound.
        x, z = vs(3906, 2)
        y = V(3908)
        got, small, one, init, step = split(fail, 5)
        small = rw(old, lambda t: A(x, Ball(y, h.big, IF(self.graph(self.params, x, y), LE(y, t)))), small)
        zero = pack(got, small, one, init, step)
        assert zero.f == poscase.f
        return split(decide(pos.f, poscase, zero), 5)

    def run(self):
        h = self.h
        args = self.params
        i, v, w, z = vs(1670, 4)
        total, small, one, init, step = self.contract()
        read = lambda v: self.graph(args, i, v)
        result = Bex(V(1560), self.B, read(V(1560)))

        def got(lz, data):
            l = use(inst(at(small, i), z, lz), data)
            return give(result, z, le_lt(l, self.cap), data)
        h.totals[self.tab] = abstract(get(at(total, i), z, got), [*args, i])
        assert h.totals[self.tab].f == self.tab.total()
        extend = lambda v: lt_trans(hyp(LT(v, h.B)), h.into)
        l = inst(at(small, i), v, extend(v))
        u = many(at(one, i), (v, extend(v)), (w, extend(w)))
        h.limits[self.tab] = abstract(intro_all([(v, h.B)], l), [*args, i])
        h.unique[self.tab] = abstract(intro_all([(v, h.B), (w, h.B)], u), [*args, i])
        scan = self.scan
        i = scan.i
        params = scan.params
        init, step = (at(gens(args, p), *params) for p in (init, step))
        self.params = params

        def put(p, a, e):
            l, r = e.proof(a)
            return use(inst(p, e(a), lt_trans(l, h.into)), r)

        def first(e):
            return put(init, scan(W.Z), e)

        def advance(e):
            li = e.bound(i, self.n)
            nxt = put(put(inst(step, i, li), scan(suc(i)), e), scan(i), e)
            l = le_lt(le_le(upper(scan.weight, e), D.factor(le_lt(pa(5, i), li), self.L)), self.cap)
            return use(inst(nxt, e(scan.weight), lt_trans(l, h.into)), self.value(e, i, li))
        return (prove(params, eq(scan(W.Z), W.Z), first),
                prove(params + [i], eq(scan(suc(i)), scan(i) + scan.weight), advance))
