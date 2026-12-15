"""Equation writer for the bounded arithmetic graphs.

A circuit shares common subexpressions, in dependency order. A claim
quantifies all intermediate results with explicit bounds. Pool values
are local eigenvariables removed at the end of the calculation.
"""
from polybase import *
from algebra import Pool
from field import plus as X, times as M


def relation(k, a, b, c):
    return (polyadd if k == '+' else polymul)(a, b, c)


def limit(k, a, b):
    return upper((add if k == '+' else mul)(a, b))


def sh(x, odd=False):
    if isinstance(x, int):
        return make(x, odd)
    return ('odd' if odd else 'even', x)


def rewrite_expr(t, replace):
    if t in replace:
        return replace[t]
    if isinstance(t, int):
        op, *xs = W.expr[t]
        if op == '+':
            if xs[0] == xs[1]:
                return sh(rewrite_expr(xs[0], replace))
            if xs[1] == W.O:
                return sh(rewrite_expr(W.expr[xs[0]][1], replace), True)
        return t
    if len(t) == 2:
        return sh(rewrite_expr(t[1], replace), t[0] == 'odd')
    return (t[0], *(rewrite_expr(a, replace) for a in t[1:]))


def variables(*ts):
    seen = {}

    def name(t):
        if isinstance(t, int):
            return t
        if len(t) == 2:
            return make(name(t[1]), t[0] == 'odd')
        if t not in seen:
            k, x, y = t
            a, b = name(x), name(y)
            w = V(3000 + len(seen))
            seen[t] = (w, limit(k, a, b), relation(k, a, b, w))
        return seen[t][0]
    outs = [name(t) for t in ts]
    return seen, outs


def statement(l, r):
    seen, (a, b) = variables(l, r)
    goal = EQ(a, b)
    for w, n, g in reversed(list(seen.values())):
        goal = Ball(w, n, IF(g, goal))
    return goal


def define(name, *args):
    z, o = W.Z, W.O
    x, y, v = (*args, z, z)[:3]
    return {
        '+0': (X(x, z), x), '++': (X(x, x), z), '+c': (X(x, y), X(y, x)),
        '+a': (X(X(x, y), v), X(x, X(y, v))),
        'linear': (X(sh(x), sh(y)), sh(X(x, y))),
        'last': (sh(x, True), X(sh(x), o)),
        '*0': (M(x, z), z), '0*': (M(z, x), z),
        'even': (M(x, sh(y)), sh(M(x, y))),
        'odd': (M(x, sh(y, True)), X(sh(M(x, y)), x)),
        '*1': (M(x, o), x), '1*': (M(o, x), x),
        'move': (M(sh(x), y), sh(M(x, y))),
        'left': (M(X(x, y), v), X(M(x, v), M(y, v))),
        '*c': (M(x, y), M(y, x)),
        'd': (M(x, X(y, v)), X(M(x, y), M(x, v))),
        '*a': (M(M(x, y), v), M(x, M(y, v))),
    }[name]
arities = {'+0': 1, '++': 1, '+c': 2, '+a': 3, 'linear': 2, 'last': 1, '*0': 1, '0*': 1, 'even': 2, 'odd': 2, '*1': 1, '1*': 1, 'move': 2, 'left': 3, '*c': 2, 'd': 3, '*a': 3}


def parameters(name):
    return vv(2800 + 4 * list(arities).index(name), arities[name])


def claim(name):
    args = parameters(name)
    return W.All(args, statement(*define(name, *args)))


class Calc(Pool):
    def __init__(self, ops, rules, start=3100):
        self.ops, self.rules = ops, rules
        self.names, self.read, self.graphs, self.memo, self.bounds = {}, {}, {}, {}, {}
        self.next = start
        self.rec = []
        self.by_args = {}

    def register(self, t, w, g):
        self.by_args[t[0], self.val(t[1]), self.val(t[2])] = w, g
        self.names[t] = w
        self.read[w] = t
        self.graphs[t] = g
        self.bounds[w] = proj(g, 0)

    def val(self, t):
        if isinstance(t, int):
            return t
        if len(t) == 2:
            return make(self.val(t[1]), t[0] == 'odd')
        if t not in self.names:
            k, x, y = t
            a, b = self.val(x), self.val(y)
            if (k, a, b) in self.by_args:
                w, g = self.by_args[k, a, b]
                self.names[t], self.graphs[t] = w, g
                return w
            e = op(self.ops, a, b)[int(k == '*')][0]
            w = V(self.next)
            self.next += 1
            self.rec.append((e, w))
            self.register(t, w, hyp(relation(k, a, b, w)))
        return self.names[t]

    def match(self, t, w, g):
        k, x, y = t
        unique = op(self.ops, self.val(x), self.val(y))[int(k == '*')][2]
        return law(unique, self.val(t), w, self.graph(t), g)

    def at_bit(self, t, i, di):
        k, x, y = t
        read = op(self.ops, self.val(x), self.val(y))[int(k == '*')][1]
        return law(read, self.val(t), i, self.graph(t), di)

    def equal(self, k, px, py):
        a, b = D.data(px)
        c, d = D.data(py)
        t = (k, self.term(a), self.term(c))
        w = self.val(t)
        if a == b and c == d:
            return refl(w)
        g = self.graph(t)
        if a != b:
            g = rw(px, lambda u: relation(k, u, c, w), g)
        if c != d:
            g = rw(py, lambda u: relation(k, b, u, w), g)
        return flip(self.match((k, self.term(b), self.term(d)), w, g))

    def instance(self, p, l, r, replace=None):
        for t in variables(l, r)[0]:
            key = rewrite_expr(t, replace or {})
            w = self.val(key)
            p = law(p, w, self.bounds[w], self.graph(key))
        return p

    def law(self, name, *args):
        key = (name, *args)
        if key not in self.memo:
            p = at(self.rules[name], *map(self.val, args))
            xs = parameters(name)
            self.memo[key] = self.instance(p, *define(name, *xs), replace=dict(zip(xs, args)))
        return self.memo[key]

    def close(self, l, r, fn):
        """Install the gates of the current goal as hypotheses and discharge them."""
        seen, out = variables(l, r)
        names = {}

        def renamed(f):
            for a, b in names.items():
                f = W.sub(f, a, b)
            return f
        for t, (w, _, g) in seen.items():
            names[w] = V(3050 + len(names))
            self.register(t, names[w], hyp(renamed(g)))
        p = self.finish(fn())
        goal = renamed(EQ(*out))
        assert p.f == goal, (W.show(p.f), W.show(goal))
        for w, n, g in reversed(list(seen.values())):
            v = names[w]
            p = intro_all([(v, renamed(n))], intro(renamed(g), p))
            p = gen(w, at(p, w))
        return p

    def shift(self, p):
        return lift(p, twice)

    def bit_eval(self, t, i, di):
        if isinstance(t, int):
            return same_bit(bit(i, t))
        assert t[0] == '+'
        return join(self.at_bit(t, i, di), xor_lift(*(self.bit_eval(u, i, di) for u in t[1:])))

    def sum_identity(self, l, r, i, di, args):
        a, b = self.bit_eval(l, i, di), self.bit_eval(r, i, di)
        middle = boole(iff(endpoints(a)[0], endpoints(b)[0]), [bit(i, x) for x in args] + [bit(i, W.Z)], blank(i, W.Z, di, proj(di, 0)))
        return join(a, middle, reflect(b))


def register(rules, name, p):
    assert p.f == claim(name), (name, W.show(p.f), W.show(claim(name)))
    rules[name] = p


def establish(ops, rules, name, fn):
    args = parameters(name)
    l, r = define(name, *args)
    C = Calc(ops, rules)
    p = C.close(l, r, lambda: fn(C, l, r, *args))
    register(rules, name, gens(args, p))
