"""Generate the field laws from single-cell descriptions, for the two-element
table and for the quadratic extension alike."""
from algebra import *


def transport(q, k, e, f, z, g, forward=True):
    if not forward:
        e, f = flip(e), flip(f)
    if first(e) != last(e):
        g = rw(e, lambda a: graph(q, k, a, first(f), z), g)
    if first(f) != last(f):
        g = rw(f, lambda b: graph(q, k, last(e), b, z), g)
    return g


class Level:
    def prove(self):
        q = self.q
        props = {'size': self.size}
        x, y, z, w = inputs(4)
        free = lambda n: [(t, q) for t in inputs(n)]
        for k in '+*':
            def total(e):
                t, u = e[x], e[y]
                v, bound, cell_ = self.cell(k, t, u)
                out, _ = self.rep(v)
                p = use(proj(inst(cell_, out, bound), 1), refl(out))
                p = transport(q, k, self.eq[x], self.eq[y], out, p, False)
                return give(Bex(z, q, graph(q, k, x, y, z)), out, bound, p)
            props[k + 't'] = intro_all(free(2), self.run(2, total))

            def unique(e):
                _, _, cell_ = self.cell(k, e[x], e[y])

                def read(v):
                    p = hyp(graph(q, k, x, y, v))
                    return use(proj(inst(cell_, v, hyp(LT(v, q))), 0),
                               transport(q, k, self.eq[x], self.eq[y], v, p))
                return trans(read(z), flip(read(w)))
            props[k + 'u'] = intro_all(free(4), intros([graph(q, k, x, y, v) for v in (z, w)],
                                                    self.run(2, unique)))

        def relation(n, ts, missing=False):
            steps, out = flatten(*ts)

            def process(e):
                e = e.copy()
                eq = self.eq.copy()
                for k, s, t, v in steps:
                    u, _, cell_ = self.cell(k, e[s], e[t])
                    rel = hyp(graph(q, k, s, t, v))
                    eq[v] = use(proj(inst(cell_, v, hyp(LT(v, q))), 0),
                              transport(q, k, eq[s], eq[t], v, rel))
                    e[v] = u
                if missing:
                    return ne(eq[out[0]], self.avoid(e[x], e[out[0]]))
                a, b = out
                return combine(eq[a], self.same(e[a], e[b]), flip(eq[b]))
            return intro_all(free(n) + [(v, q) for *_, v in steps],
                  intros([graph(q, *s) for s in steps], self.run(n, process)))
        for name, (n, l, r) in laws().items():
            props[name] = relation(n, [l, r])

        def invert(e):
            nz = ne(flip(self.eq[x]), hyp(-EQ(x, W.Z)))
            goal = Bex(y, q, graph(q, '*', x, y, W.O))

            def result(v, product):
                r, _, cell_ = self.cell('*', e[x], v)
                pr = use(proj(inst(cell_, W.O, self.size), 1), flip(product))
                w, lt = self.rep(v)
                return give(goal, w, lt, transport(q, '*', self.eq[x], refl(w), W.O, pr, False))
            return self.inv(e[x], nz, result, goal)
        props['inv'] = intro_all(free(1), intro(-EQ(x, W.Z), self.run(1, invert)))
        for name, formula in ax(q).items():
            assert props[name].f == formula, name
        missing = relation(1, [plus(sq(x), x)], True)
        half, bound, same = self.half()
        assert missing.f == miss(q, half)
        return pair(pack(*props.values()), give(-W.expr[-good(q)][2], half, bound, pair(same, missing)))


class Base(Level):
    def __init__(self, table_):
        self.q = twice(W.O)
        self.size = at(D.gt, W.O)
        self.tab = dict(zip(table(), split(table_, 8)))
        self.lt = {W.Z: lt_trans(pa(6), self.size), W.O: self.size}

    def run(self, n, fn):
        e = {W.Z: W.Z, W.O: W.O}
        self.eq = {t: refl(t) for t in e}

        def go(xs):
            if not xs:
                return fn(e)
            x, *rest = xs

            def branch(h):
                e[x] = last(h)
                self.eq[x] = h
                return go(rest)

            def lower(lt):
                return branch(D.anti(D.from_succ(x, W.Z, H(flip(trans(pa(3, W.Z, W.O), pa(1, W.O))), lt)), pa(5, x)))
            return D.with_le(D.from_succ(x, W.O, hyp(LT(x, self.q))), lower, branch)
        return go(inputs(n))

    def rep(self, v):
        return v, self.lt[v]

    def half(self):
        return W.O, self.size, refl(self.q)

    def cell(self, k, t, u):
        w = bit(k, t, u)
        return w, self.lt[w], self.tab[k, t, u]

    def same(self, t, u):
        assert t == u
        return refl(t)

    def inv(self, t, nz, result, goal):
        if t == W.Z:
            return absurd(refl(t), nz, goal)
        return result(W.O, refl(W.O))

    def avoid(self, t, u):
        assert u == W.Z
        return prove_by_contra(EQ(W.Z, W.O), L(hyp(EQ(W.Z, W.O)), pa(6)), pa(15, W.O))


class Extension(Level):
    def __init__(self, r, c, lc, half, local_, field_, missed):
        self.r, self.c, self.lc, self.half_ = r, c, lc, half
        self.q = mul(r, r)
        self.axioms = prior(r, field_)
        self.missed = missed
        self.gates = dict(zip('+*', split(local_)))
        self.pos = lt_trans(pa(6), self.axioms['size'])
        self.size = lt_le(self.axioms['size'], D.factor(self.pos, r))

    def run(self, n, fn):
        r = self.r
        e = {t: (t, W.Z) for t in [W.Z, W.O]}
        self.eq = {t: flip(P.identity_eq(word(r, t, W.Z), t)) for t in e}
        bounds = {self.c: self.lc}

        def go(i):
            if i == n:
                self.p = Pool(r, self.axioms, bounds)
                self.cache = {}
                return self.p.finish(fn(e))
            x = inputs(n)[i]
            a, b = vv(770 + 2 * i, 2)

            def read(_, la, eq):
                lo, _ = D.under(r, x, self.pos, b, a, la, eq)
                big = hyp(LE(r, b))
                lb = prove_by_contra(big.f, hyp(LT(x, self.q)), le_le(D.times_l(self.pos, big), lo))
                e[x] = a, b
                self.eq[x] = eq
                bounds[a], bounds[b] = la, lb
                return go(i + 1)
            return wrap_ex(at(use(at(D.div, r), self.pos), x), [b, a], read)
        return go(0)

    def half(self):
        v = mul(self.r, self.c)
        return v, D.mul_l(self.pos, self.lc), trans(flip(pa(14, self.r, self.c, self.c)),
                                                  lift(self.half_, lambda a: mul(self.r, a)))

    def rep(self, t):
        if t not in self.cache:
            (a, la), (b, lb) = self.p.args(*t)
            v = word(self.r, a, b)
            hi = H(flip(D.succmul(self.r, b)), D.add_l(mul(self.r, b), la))
            self.cache[t] = v, lt_le(hi, D.times_l(self.pos, D.discard(b, self.r, lb)))
        return self.cache[t]

    def cell(self, k, t, u):
        terms = liftop(self.c, k, t, u)
        steps = flatten(*liftop(self.c, k, tuple(inputs(4)[:2]), tuple(inputs(4)[2:])))[0]
        cell_ = self.p.inst(self.gates[k], list(t + u), steps)
        return terms, self.rep(terms)[1], cell_

    def same(self, t, u):
        a, b = [self.p.eq(x, y) for x, y in zip(t, u)]
        return combine(lift(a, lambda v: word(self.r, v, first(b))),
                       lift(b, lambda v: word(self.r, last(a), v)))

    def avoid(self, t, u):
        # If upper(u)=c, the old missing value is attained at upper(t).
        a, b = t
        A, B = u
        p = self.p
        v, lt = self.rep(u)
        x, y = map(p.val, u)
        c, r = self.c, self.r
        e = hyp(EQ(v, mul(r, c)))
        lo, hi = D.under(r, v, self.pos, y, x, p.arg(A)[1], refl(v))
        lo2 = right(flip(e), pa(15, mul(r, c)))
        hi2 = L(flip(e), D.mul_l(self.pos, at(D.gt, c)))
        same = D.compare(self.pos, y, c, lo, hi, lo2, hi2)
        return prove_by_contra(e.f, trans(p.eq(plus(sq(b), b), B), same), p.missing(self.missed, b))

    def norm_nz(self, a, b, nz, norm):
        p = self.p
        # Derive a contradiction under norm=0. Subcalculations with extra
        # hypotheses use independent witness scopes.
        bad = hyp(EQ(p.val(norm), W.Z))
        bz = hyp(EQ(b, W.Z))
        az = hyp(-EQ(a, W.Z))
        zero = p.via(norm, p.add(p.vary('*', p.vary('+', bz, a, 1), a, 1),
                         p.vary('*', p.mul(bz, bz), self.c, 1)), sq(a))
        aa = combine(flip(zero), bad, flip(p.law('*0', a)))
        p1 = Pool(self.r, self.axioms, p.bounds, p.next)
        # Match the duplicate values in the subcalculation by functionality.
        def copy(q):
            q.names = p.names.copy()
            q.read = p.read.copy()
            q.graphs = p.graphs.copy()
            return q
        p1 = copy(p1)
        a0 = prove_by_contra(az.f, p1.finish(p1.cancel(a, a, W.Z, az, aa)), az)
        vanish = combine(lift(bz, lambda t: word(self.r, a, t)),
                       P.identity_eq(word(self.r, a, W.Z), a), a0)
        bn = prove_by_contra(bz.f, vanish, nz)
        s = copy(Pool(self.r, self.axioms, p.bounds, p.next))
        r, unit = s.inverse(b, bn)
        # Multiply norm by r^2 and replace b*r by one.
        u = times(a, r)
        invstep = s.add(s.add(s.reflex(sq(u)), s.vary('*', unit, u, 1)),
                       s.vary('*', s.mul(unit, unit), self.c, 1))
        # norm*r^2 + c = c, but its expansion is u^2+u.
        val = times(norm, sq(r))
        eq = s.via(plus(sq(u), u), s.vary('+', flip(invstep), self.c), plus(val, self.c))
        conflict = trans(eq, s.via(plus(val, self.c), s.vary('+', s.vary('*', bad, sq(r)), self.c), self.c))
        return prove_by_contra(bad.f, s.finish(prove_by_contra(bad.f, conflict, s.missing(self.missed, u))), bad)

    def inv(self, t, nz, result, goal):
        a, b = t
        p = self.p
        norm = plus(times(a, plus(a, b)), times(self.c, sq(b)))
        r, unit = p.inverse(norm, self.norm_nz(a, b, nz, norm))
        v = times(plus(a, b), r), times(b, r)
        lo, hi = liftop(self.c, '*', t, v)
        lower = p.via(lo, unit, W.O)
        upper = p.eq(hi, W.Z)
        one = combine(lift(lower, lambda x: word(self.r, x, first(upper))),
                    lift(upper, lambda y: word(self.r, W.O, y)),
                    P.identity_eq(word(self.r, W.O, W.Z), W.O))
        return result(v, one)
