"""Realize bounded prefix tables by concrete tape formulas and LK proofs."""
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
    def __init__(self, bits=(), maxima=None):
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
        # The digit templates use arithmetic parameter names chosen for this module.
        bl.setup()
        bl.h, bl.B, bl.U, bl.K, bl.VV = self.H, self.B, self.U, self.K, self.m
        smooth.Z, smooth.O = W.Z, W.O
        smooth.a, smooth.c, smooth.k = vs(240, 3)
        ranks.h, ranks.B, ranks.U, ranks.m = self.H, self.B, self.U, self.m
        ranks.Z, ranks.O = W.Z, W.O
        tape = at(reuse.copy('tape'), self.H, self.B, self.U, self.m)
        tx = [assume('storage ' + str(j), f) for j, f in enumerate(ranks.conditions())]
        self.initial, self.update, self.single, self.readall = split(apply(tape, *tx), 4)
        self.pos = proj(tx[2], 0)
        self.large = assume('two digits', LT(W.O, self.B))
        S.actual = self

    def close(self, params, p):
        return gens([self.H, self.B, self.U, self.m, *params], intros(S.conditions, p))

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
        formula = EQ(w, add(v, value))
        for a, b in reversed(names):
            tab, xs = a.parts
            formula = Ball(b, self.B, IF(tab.graph(xs, b), formula))
        return formula, names

    def entry(self, args, X, k):
        _, _, u, v = self.sym[:4]
        return Bex(u, self.B, Bex(v, self.B, conj(bl.read(X, k, u), bl.read(X, suc(k), v),
                                    self.universal(args, k, u, v)[0])))

    def path(self, args, X, t):
        i = self.sym[1]
        return Ball(i, t, self.entry(args, X, i))

    def valid(self, args, t, v):
        X = self.sym[0]
        return Bex(X, self.K, conj(bl.read(X, W.Z, W.Z), self.path(args, X, t), bl.read(X, t, v)))

    def graph(self, args, t, v):
        return clamp(LT(t, suc(self.n)), v, self.valid(args, t, v))

    def witness(self, t, v, X, lX, start, edges, last):
        return give(self.valid(self.params, t, v), X, lX, pack(start, edges, last))

    def active(self, t, lv, pr):
        return use(proj(pr, 0), lv)

    def emit(self, t, v, lt, pr):
        return pair(intro(lt.f, pr), intro(-lt.f, absurd(lt, hyp(-lt.f), EQ(v, W.Z))))

    def existence(self):
        Z, O = W.Z, W.O
        i, j, v, w, X, Y, r, s = vs(1620, 8)
        N = self.n
        h = self.h
        args = self.params

        def body(t):
            return Bex(v, self.B, AND(self.valid(args, t, v), LE(v, mul(t, self.L))))

        def goal(t):
            return IF(LT(t, suc(N)), body(t))

        def init(lx, rx):
            entries = gen(j, intro(LT(j, Z), absurd(hyp(LT(j, Z)), pa(5, j), self.entry(args, X, j))))
            # Bind the actual position symbol used in the formula.
            j0 = self.sym[1]
            entries = gen(j0, at(entries, j0))
            term = self.witness(Z, Z, X, lx, rx, entries, rx)
            return give(body(Z), Z, h.pos, pair(term, pa(5, mul(Z, self.L))))
        start = intro(LT(Z, suc(N)), get(inst(h.initial, Z, h.pos), X, init))
        step_guard = hyp(LT(suc(i), suc(N)))
        li = use(at(D.pred, i, N), step_guard)
        si = lt_trans(li, at(D.gt, N))
        ih = use(hyp(goal(i)), si)

        def advance(lv, data):
            code, old_bound = split(data)

            def got(lx, history):
                start, edges, last = split(history, 3)
                env = Env([], [], 1800)
                weight = self.weight(args, i)
                value = env(weight)
                val = add(v, value)
                high = right(flip(distribute_right(i, O, self.L)), right(
                    lift(flip(trans(pa(12, O, self.L), pa(10, self.L))), lambda a: add(mul(i, self.L), a)),
                    plus_bounds(old_bound, upper(weight, env))))
                full = right(pa(12, self.L, N), left(pa(12, self.L, suc(i)), P.scale(self.L, D.discard(i, N, li))))
                size = le_lt(le_le(high, full), self.cap)
                wrote = many(h.update, (i, lt_le(li, self.ht)), (X, lx), (val, size))

                def done(ly, update):
                    written, copy = split(update)

                    def keep(t, l, u, lu, read):
                        return use(many(copy, (t, l), (u, lu)), read)
                    first = keep(Z, at(D.zgt, i), Z, h.pos, start)
                    ending = keep(i, at(D.gt, i), v, lv, last)
                    # Compare all reads of the increment with the chosen ones.
                    all_, views = self.universal(args, i, v, val)
                    env2 = Env([], views)
                    agrees = lift(equal_terms(weight, env2, env), lambda a: add(v, a))
                    fact = flip(agrees)
                    for a, b in reversed(views):
                        tab, xs = a.parts
                        fact = gen(b, intros([LT(b, self.B), tab.graph(xs, b)], fact))
                    assert fact.f == all_
                    final = intro_exists(self.entry(args, Y, i), [(v, lv), (val, size)], pack(ending, written, fact))
                    lj = hyp(LT(j, suc(i)))
                    earlier = hyp(LT(j, i))

                    def old(lr, ls, old):
                        rx, sx, rule = split(old, 3)
                        a = keep(j, lt_trans(earlier, at(D.gt, i)), r, lr, rx)
                        b = keep(suc(j), add_lt(earlier, O), s, ls, sx)
                        return intro_exists(self.entry(args, Y, j), [(r, lr), (s, ls)], pack(a, b, rule))
                    past = wrap_ex(inst(edges, j, earlier), [r, s], old)
                    current = rw(flip(hyp(EQ(j, i))), lambda z: self.entry(args, Y, z), final)
                    step = gen(j, intro(lj.f, cases(use(at(D.last, j, i), lj), past, current)))
                    key = self.sym[1]
                    trace = gen(key, at(step, key))
                    new = self.witness(suc(i), val, Y, ly, first, trace, written)
                    return give(body(suc(i)), val, size, pair(new, high))
                return env.finish(get(wrote, Y, done))
            return get(code, X, got)
        step = intro(step_guard.f, get(ih, v, advance))
        return induction(i, goal(i), start, step)

    def initial(self, v, lv, pr):
        X = V(1640)

        def code(lx, details):
            a, _, b = split(details, 3)
            return read_unique((X, lx), at(D.zgt, self.h.H), v, W.Z, lv, self.h.pos, b, a)
        return get(pr, X, code)

    def before(self, i, li, v, lv, pr, env, fn, offset=0):
        # Restriction of an actual code to its predecessor and its last edge.
        X, r, s, j = vs(1641 + offset, 4)
        args = self.params

        def learn(lx, history):
            seed, entries, end = split(history, 3)

            def last(lr, ls, contents):
                a, b, reads = split(contents, 3)
                same = read_unique((X, lx), add_lt(lt_le(li, self.ht), W.O), v, s, lv, ls, end, b)
                lj = hyp(LT(j, i))
                early = gen(j, intro(lj.f, inst(entries, j, lt_trans(lj, at(D.gt, i)))))
                key = self.sym[1]
                early = gen(key, at(early, key))
                prev = self.witness(i, r, X, lx, seed, early, a)
                for term, _ in self.universal(args, i, r, s)[1]:
                    lb, pt = env.proof(term)
                    reads = use(inst(reads, env(term), lb), pt)
                return fn(r, lr, prev, trans(same, reads))
            return wrap_ex(inst(entries, i, at(D.gt, i)), [r, s], last)
        return get(pr, X, learn)

    def compare(self):
        v, w, i = vs(1650, 3)
        N = self.n
        args = self.params

        def goal(t):
            u = self.valid(args, t, v)
            y = self.valid(args, t, w)
            return IF(LT(t, suc(N)), Ball(v, self.B, Ball(w, self.B, chain(u, y, EQ(v, w)))))
        lv, lw = hyp(LT(v, self.B)), hyp(LT(w, self.B))

        def wrap(t, fn):
            a, b = hyp(self.valid(args, t, v)), hyp(self.valid(args, t, w))
            return intro(LT(t, suc(N)), intro_all([(v, self.B), (w, self.B)], intros([a.f, b.f], fn(a, b))))
        start = wrap(W.Z, lambda a, b: trans(self.initial(v, lv, a), flip(self.initial(w, lw, b))))
        li = use(at(D.pred, i, N), hyp(LT(suc(i), suc(N))))
        smaller = use(hyp(goal(i)), lt_trans(li, at(D.gt, N)))

        def advance(a, b):
            env = Env([], [])

            def first(u, lu, old, eq0):
                def second(z, lz, old2, eq2):
                    v0 = apply(many(smaller, (u, lu), (z, lz)), old, old2)
                    common = lift(v0, lambda t: add(t, env(self.weight(args, i))))
                    return combine(eq0, common, flip(eq2))
                return self.before(i, li, w, lw, b, env, second, 4)
            return env.finish(self.before(i, li, v, lv, a, env, first))
        step = wrap(suc(i), advance)
        return induction(i, goal(i), start, step)

    def run(self):
        h = self.h
        args = self.params
        i, v, w, z = vs(1670, 4)
        N = self.n
        le = LT(i, suc(N))
        existence = self.existence()
        unique = self.compare()

        def graph(v):
            return self.graph(args, i, v)
        lv, lw = hyp(LT(v, self.B)), hyp(LT(w, self.B))
        rv, rw0 = hyp(graph(v)), hyp(graph(w))
        lt = hyp(le)
        prior = use(at(existence, i), lt)
        result = Bex(V(1560), self.B, self.graph(args, i, V(1560)))

        def got(ly, info):
            return give(result, z, ly, self.emit(i, z, lt, proj(info, 0)))
        fail = pair(otherwise(le, self.valid(args, i, W.Z)), intro(-le, refl(W.Z)))
        alt = give(result, W.Z, h.pos, fail)
        total = decide(le, get(prior, z, got), alt)
        h.totals[self.tab] = abstract(total, [*args, i])
        assert h.totals[self.tab].f == self.tab.total()
        both = use(at(unique, i), lt)

        def actual(pr):
            return use(proj(pr, 0), lt)

        def none(pr):
            return use(proj(pr, 1), hyp(-le))
        same = apply(many(both, (v, lv), (w, lw)), actual(rv), actual(rw0))
        choices = decide(le, same, trans(none(rv), flip(none(rw0))))
        h.unique[self.tab] = abstract(intro_all([(v, self.B), (w, self.B)], intros([rv.f, rw0.f], choices)), [*args, i])

        def limit(lz, info):
            yes, small = split(info)
            eq = apply(many(both, (v, lv), (z, lz)), actual(rv), yes)
            up = P.scale(self.L, D.from_succ(i, N, lt))
            bound = right(pa(12, self.L, N), left(pa(12, self.L, i), up))
            return left(flip(eq), le_le(small, bound))
        limited = decide(le, get(prior, z, limit), left(flip(none(rv)), pa(5, self.bound)))
        h.limits[self.tab] = abstract(intro_all([(v, self.B)], intro(rv.f, limited)), [*args, i])
        return self.claims(unique)

    def claims(self, unique):
        scan = self.scan
        i = scan.i
        params = scan.params

        def start(e):
            v = scan(W.Z)
            lv, rd = e.proof(v)
            return self.initial(e(v), lv, use(proj(rd, 0), at(D.zgt, self.n)))

        def step(e):
            a, b = scan(i), scan(suc(i))
            la, ra = e.proof(a)
            lb, rb = e.proof(b)
            li = e.bound(i, self.n)
            l0 = lt_trans(li, at(D.gt, self.n))
            nxt = use(proj(rb, 0), add_lt(li, W.O))
            single = use(at(unique, i), l0)

            def advance(r, lr, pr, eq):
                same = apply(many(single, (r, lr), (e(a), la)), pr, use(proj(ra, 0), l0))
                return trans(eq, lift(same, lambda t: add(t, e(scan.weight))))
            return self.before(i, li, e(b), lb, nxt, e, advance)
        unique = at(gens(self.params, unique), *params)
        self.params = params
        return (prove(params, eq(scan(W.Z), W.Z), start),
                prove(params + [i], eq(scan(suc(i)), scan(i) + scan.weight), step))
