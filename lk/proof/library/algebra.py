"""Generate equational calculations with existential witnesses for every
field operation. No auxiliary symbols or function variables in the LK file."""
from field import *


class Pool:
    def __init__(self, q, axioms, bounds=(), start=2050):
        self.q, self.h = q, axioms
        self.bounds = {W.Z: lt_trans(pa(6), axioms['size']), W.O: axioms['size']}
        self.bounds.update(bounds)
        self.next = start
        self.rec = []
        self.names = {}
        self.read = {}
        self.graphs = {}
        self.memo = {}

    def bind(self, t, exists):
        w = V(self.next)
        self.next += 1
        self.rec.append((exists, w))
        lt = LT(w, self.q)
        rel = -W.expr[-W.sub(W.expr[exists.f][2], W.expr[exists.f][1], w)][2]
        self.bounds[w] = hyp(lt)
        if t is not None:
            self.names[t] = w
            self.read[w] = t
        return w, hyp(rel)

    def finish(self, p):
        for ex, w in reversed(self.rec):
            if not any(W.masks[abs(f)] & W.masks[w] for f in p.ctx | {p.f}):
                continue

            def eliminate(lt, g):
                return cut(lt, cut(g, p))
            p = get(ex, w, eliminate)
        return p

    def val(self, t):
        if isinstance(t, int):
            assert t in self.bounds
            return t
        if t not in self.names:
            k, x, y = t
            args = self.args(x, y)
            e = many(self.h[k + 't'], *args)
            w, g = self.bind(t, e)
            assert g.f == graph(self.q, k, args[0][0], args[1][0], w)
            self.graphs[t] = g
        return self.names[t]

    def term(self, i):
        return self.read.get(i, i)

    def arg(self, t):
        x = self.val(t)
        return x, self.bounds[x]

    def args(self, *ts):
        return list(map(self.arg, ts))

    def graph(self, t):
        self.val(t)
        return self.graphs[t]

    def inst(self, p, variables, steps):
        env = {W.Z: W.Z, W.O: W.O, **dict(zip(inputs(len(variables)), variables))}
        args = self.args(*variables)
        facts = []
        for k, x, y, w in steps:
            t = env[w] = (k, env.get(x, x), env.get(y, y))
            args.append(self.arg(t))
            facts.append(self.graph(t))
        return apply(many(p, *args), *facts)

    def law(self, name, *ts):
        key = (name, *ts)
        if key not in self.memo:
            n, l, r = laws()[name]
            assert n == len(ts)
            self.memo[key] = self.inst(self.h[name], ts, flatten(l, r)[0])
        return self.memo[key]

    def missing(self, missed, x):
        return self.inst(missed, [x], flatten(plus(sq(V(700)), V(700)))[0])

    def match(self, t, w, g):
        k, x, y = t
        return apply(many(self.h[k + 'u'], *self.args(x, y, t, w)), self.graph(t), g)

    def inverse(self, x, nz):
        p = use(inst(self.h['inv'], *self.arg(x)), nz)
        r, g = self.bind(None, p)
        return r, self.match(times(x, r), W.O, g)

    def reflex(self, t):
        return refl(self.val(t))

    def equal(self, k, px, py):
        x, u = map(self.term, ends(px))
        y, v = map(self.term, ends(py))
        if x == u and y == v:
            return self.reflex((k, x, y))
        g = self.graph((k, x, y))
        w = self.val((k, x, y))
        if x != u:
            g = rw(px, lambda z: graph(self.q, k, z, self.val(y), w), g)
        if y != v:
            g = rw(py, lambda z: graph(self.q, k, self.val(u), z, w), g)
        return flip(self.match((k, u, v), w, g))

    def add(self, p, r):
        return self.equal('+', p, r)

    def mul(self, p, r):
        return self.equal('*', p, r)

    def vary(self, k, p, t, side=0):
        r = self.reflex(t)
        return self.equal(k, r, p) if side else self.equal(k, p, r)

    def normend(self, p):
        return self.term(last(p))

    def insert(self, k, x, y):
        unit = W.Z if k == '+' else W.O
        lastlaw = '+0' if k == '+' else '*1'

        def comm(a, b):
            return self.law(k + 'c', a, b)

        def assoc(a, b, c):
            return self.law(k + 'a', a, b, c)
        if x == unit:
            return trans(comm(x, y), self.law(lastlaw, y))
        if y == unit:
            return self.law(lastlaw, x)
        if isinstance(y, int) or y[0] != k:
            if k == '+' and x == y:
                return self.law('++', x)
            return self.reflex((k, x, y)) if self.key(x) <= self.key(y) else comm(x, y)
        _, b, c = y
        if k == '+' and x == b:
            return P.link(flip(assoc(x, x, c)), self.vary(k, self.law('++', x), c),
                comm(W.Z, c), self.law('+0', c))
        if self.key(x) <= self.key(b):
            return self.reflex((k, x, y))
        tail = self.insert(k, x, c)
        result = P.link(flip(assoc(x, b, c)), self.vary(k, comm(x, b), c),
            assoc(b, x, c), self.vary(k, tail, b, 1))
        if k == '+' and last(tail) == unit:
            return trans(result, self.law('+0', b))
        return result

    @staticmethod
    def key(t):
        if isinstance(t, int):
            return (t,)
        return Pool.key(t[1]) + Pool.key(t[2])

    def merge(self, k, x, y):
        if isinstance(x, int) or x[0] != k:
            return self.insert(k, x, y)
        _, a, b = x
        tail = self.merge(k, b, y)
        return P.link(self.law(k + 'a', a, b, y), self.vary(k, tail, a, 1),
                      self.insert(k, a, self.normend(tail)))

    def product(self, x, y):
        if y == W.Z:
            return self.law('*0', x)
        if x == W.Z:
            return trans(self.law('*c', x, y), self.law('*0', y))
        if not isinstance(y, int) and y[0] == '+':
            _, a, b = y
            u, v = self.product(x, a), self.product(x, b)
            return P.link(self.law('d', x, a, b), self.add(u, v),
                          self.merge('+', self.normend(u), self.normend(v)))
        if not isinstance(x, int) and x[0] == '+':
            return trans(self.law('*c', x, y), self.product(y, x))
        return self.merge('*', x, y)

    def normal(self, t):
        if isinstance(t, int):
            return self.reflex(t)
        if t not in self.memo:
            k, x, y = t
            l, r = self.normal(x), self.normal(y)
            a, b = self.normend(l), self.normend(r)
            norm = self.product(a, b) if k == '*' else self.merge('+', a, b)
            self.memo[t] = P.link(self.equal(k, l, r), norm)
        return self.memo[t]

    def eq(self, t, u):
        if t == u:
            return self.reflex(t)
        p, r = self.normal(t), self.normal(u)
        assert last(p) == last(r), (t, u, self.normend(p), self.normend(r))
        return P.link(p, flip(r))

    def via(self, x, p, y):
        a, b = map(self.term, ends(p))
        return P.link(self.eq(x, a), p, self.eq(b, y))

    def cancel(self, x, y, z, nz, e):
        # x*y=x*z and x nonzero
        r, h = self.inverse(x, nz)
        return P.link(flip(self.via(times(r, times(x, y)), self.vary('*', h, y), y)),
                      self.vary('*', e, r, 1), self.via(times(r, times(x, z)), self.vary('*', h, z), z))
