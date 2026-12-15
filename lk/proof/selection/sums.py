"""Proof writer for inequalities about bounded prefix tables.

A table lookup is an R atom. Every assumption is exported in the resulting
formula. No sum symbol, extra inference, implicit induction or semantic model
is used by the checker. The driver specifies the tables and the hypotheses.
"""
from common import *
from dataclasses import dataclass
import polynomial as P
from row import by_cases
from functools import cache
import sys
sys.setrecursionlimit(100000)


def vs(k, r):
    return list(map(V, range(k, k + r)))


def init(path):
    global Z, O, cap, conditions, tables, notes, limits, actual
    setup(path)
    W.subst_lemma = cache(W.subst_lemma)
    P.init()
    actual = None
    Z, O = W.Z, W.O
    cap = V(500)
    conditions = []
    tables = []
    notes = []
    limits = {}


def close(params, p):
    if actual:
        return actual.close(params, p)
    return gens([cap, *params], intros(conditions, p))


def assume(label, f):
    notes.append(label)
    conditions.append(f)
    return hyp(f)


def parse_digit(i):
    if i == 0:
        return Z
    return suc(parse_digit(i - 1))


def join(a, b):
    s = add(a, b)
    return add(mul(s, s), a)


def address(tag, indices):
    out = Z
    for t in reversed(indices):
        out = join(t, out)
    return join(parse_digit(tag), out)


def register(name, n):
    if name in tables:
        raise ValueError(name)
    tag = len(tables)
    tables.append(name)
    return Table(name, tag, n)


@dataclass(frozen=True)
class Table:
    name: str
    tag: int
    arity: int

    def __call__(self, *xs):
        assert len(xs) == self.arity
        return T('at', (self, xs))

    def graph(self, xs, z):
        if actual and self in actual.graphs:
            return actual.graphs[self](xs, z)
        return R(address(self.tag, xs), z)

    def total(self):
        args = vs(1550, self.arity)
        v = V(1560)
        return All(args, Bex(v, cap, self.graph(args, v)))


def require_total(table):
    return assume(table.name + ' total', table.total())


def use_total(table):
    if actual:
        return actual.totals[table]
    f = table.total()
    assert f in conditions
    return hyp(f)


@dataclass(frozen=True)
class T:
    op: str
    parts: tuple

    def __add__(a, b):
        return T('+', (a, num(b)))

    def __radd__(a, b):
        return num(b) + a

    def __mul__(a, b):
        return T('*', (a, num(b)))

    def __rmul__(a, b):
        return num(b) * a

    def sq(a):
        return a * a

    def dep(a, x):
        if a.op == 'n':
            return bool(W.masks[a.parts[0]] & W.masks[x])
        if a.op == 'at':
            return any(W.masks[t] & W.masks[x] for t in a.parts[1])
        return any(t.dep(x) for t in a.parts)

    def sub(a, x, t):
        if t == x:
            return a
        if a.op == 'n':
            return num(W.sub(a.parts[0], x, t))
        if a.op == 'at':
            table, xs = a.parts
            return table(*(W.sub(y, x, t) for y in xs))
        return T(a.op, tuple(y.sub(x, t) for y in a.parts))

    def leaves(a):
        if a.op == 'at':
            yield a
        elif a.op != 'n':
            for t in a.parts:
                yield from t.leaves()

    def val(a, e):
        if a.op == 'n':
            return a.parts[0]
        if a.op == 'at':
            return e.lookup(a)
        u, v = a.parts
        return W.syntax(a.op, u.val(e), v.val(e))

    def pretty(a):
        if a.op == 'n':
            return show(a.parts[0], 12)
        if a.op == 'at':
            return a.parts[0].name + '(' + ','.join(show(i, 9) for i in a.parts[1]) + ')'
        u, v = a.parts
        return '(' + u.pretty() + ' ' + a.op + ' ' + v.pretty() + ')'


def num(t):
    return t if isinstance(t, T) else T('n', (t,))


def N(i):
    return num(parse_digit(i))


def eq(a, b):
    return ('=', num(a), num(b))


def le(a, b):
    return ('le', num(a), num(b))


def lt(a, b):
    return ('<', num(a), num(b))


def not_(f):
    return ('not', f)


def implies(f, g):
    return ('if', f, g)


def both(f, g):
    return ('and', f, g)


def either(f, g):
    return ('or', f, g)


def form(f, e):
    if isinstance(f, int):
        return f
    op = f[0]
    if op == 'not':
        return -form(f[1], e)
    a, b = f[1:]
    if op in ('=', 'le', '<'):
        return {'=': EQ, 'le': LE, '<': LT}[op](a.val(e), b.val(e))
    return {'and': AND, 'or': OR, 'if': IF}[op](form(a, e), form(b, e))


def leaves(f):
    if isinstance(f, T):
        yield from f.leaves()
    elif not isinstance(f, int):
        for t in f[1:]:
            yield from leaves(t)


def replace(f, k, t):
    if isinstance(f, T):
        return f.sub(k, t)
    if isinstance(f, int):
        return W.sub(f, k, t)
    return (f[0], *(replace(v, k, t) for v in f[1:]))


def pretty(f):
    if isinstance(f, T):
        return f.pretty()
    if isinstance(f, int):
        return show(f)
    return '(' + (' ' + f[0] + ' ').join(map(pretty, f[1:])) + ')'


def bounded_all(pairs, f):
    for x, n in reversed(pairs):
        f = A(x, f) if n is None else Ball(x, n, f)
    return f


def scope_close(pairs, pr):
    for x, n in reversed(pairs):
        pr = gen(x, pr if n is None else intro(LT(x, n), pr))
    return pr


def guards(xs):
    return [(x, limits[x]) for x in xs]


class Env:
    def __init__(self, axes, exposed, extra=1750):
        self.bounds = {(x, n): hyp(LT(x, n)) for x, n in axes if n is not None}
        self.bind = dict(exposed)
        self.next = extra
        self.hidden = []

    def lookup(self, a):
        if a not in self.bind:
            if self.next >= 1950:
                raise ValueError('too many simultaneous temporary values')
            v = V(self.next)
            self.next += 1
            self.bind[a] = v
            self.hidden.append(a)
        return self.bind[a]

    def bound(self, t, n, pr=None):
        if pr is not None:
            assert pr.f == LT(t, n)
            self.bounds[t, n] = pr
        if (t, n) not in self.bounds and W.expr[n][0] == '+' and W.expr[n][2] == O:
            u = W.expr[n][1]
            if t == Z:
                self.bounds[t, n] = at(D.zgt, u)
            elif t == u:
                self.bounds[t, n] = at(D.gt, u)
            elif (t, u) in self.bounds:
                self.bounds[t, n] = lt_trans(self.bounds[t, u], at(D.gt, u))
            elif W.expr[t][0] == '+' and W.expr[t][2] == O and (W.expr[t][1], u) in self.bounds:
                self.bounds[t, n] = add_lt(self.bounds[W.expr[t][1], u], O)
        if (t, n) not in self.bounds:
            self.bounds[t, n] = hyp(LT(t, n))
        return self.bounds[t, n]

    def __call__(self, x):
        return x.val(self) if isinstance(x, T) else x

    def proof(self, a):
        v = self.lookup(a)
        t, xs = a.parts
        return hyp(LT(v, cap)), hyp(t.graph(xs, v))

    def finish(self, proof):
        for a in reversed(self.hidden):
            v = self.lookup(a)
            table, xs = a.parts
            ex = at(use_total(table), *xs)

            def elim(lv, data):
                return cut(lv, cut(data, proof))
            proof = get(ex, v, elim)
        return proof


def rebind(v, p):
    x = V(W.expr[v][1] + 400)
    assert all(not (W.masks[abs(f)] & W.masks[v]) for f in p.ctx)
    body = W.sub(p.f, v, x)
    return Fact(A(x, body), p.ctx, line('all', p.n, x, body, v))


class Statement:
    """A formula is closed over index ranges and all successful value reads."""

    def __init__(self, axes, f):
        self.args = list(axes)
        self.ast = f
        self.atoms = list(dict.fromkeys(leaves(f)))
        self.vals = vs(2600, len(self.atoms))
        self.view = list(zip(self.atoms, vs(2200, len(self.atoms))))
        raw = list(zip(self.atoms, self.vals))
        self.core = form(f, Env([], raw))
        for a, v in reversed(raw):
            table, xs = a.parts
            self.core = Ball(v, cap, IF(table.graph(xs, v), self.core))
        self.f = bounded_all(self.args, self.core)

    def prove(self, fn):
        e = Env(self.args, self.view)
        pr = e.finish(fn(e))
        for a, v in reversed(self.view):
            table, xs = a.parts
            pr = rebind(v, intros([LT(v, cap), table.graph(xs, v)], pr))
        pr = scope_close(self.args, pr)
        if pr.f != self.f:
            raise ValueError((pretty(self.ast), show(self.f, 10), show(pr.f, 10)))
        return Rule(self, pr)

    def given(self, label):
        return Rule(self, assume(label, self.f))


class Rule:
    def __init__(self, statement, proof):
        self.st = statement
        self.ast = statement.ast
        self.pr = proof
        assert proof.f == statement.f

    def use(self, e, sub=None):
        sub = sub or {}
        pr = self.pr
        for k, n in self.st.args:
            v = sub.get(k, k)
            pr = at(pr, v) if n is None else inst(pr, v, e.bound(v, n))
        for a in self.st.atoms:
            for k, t in sub.items():
                a = a.sub(k, t)
            bound, data = e.proof(a)
            pr = use(inst(pr, e(a), bound), data)
        return pr


def prove(axes, f, fn):
    return Statement(guards(axes), f).prove(fn)


def given(label, axes, f):
    return Statement(guards(axes), f).given(label)


def atom(name, arity):
    table = register(name, arity)
    if actual:
        actual.leaf(table)
    else:
        require_total(table)
    return table


class Scan:
    """Named prefix table for a pointwise nonnegative increment."""

    def __init__(self, name, i, params, weight):
        self.i = i
        self.params = list(params)
        self.weight = num(weight)
        if actual:
            self.table = register(name, len(params) + 1)
            self.zero, self.step = actual.build(self)
            return
        self.table = atom(name, len(params) + 1)
        self.zero = given(name + ' start', params, eq(self(Z), Z))
        self.step = given(name + ' step', params + [i], eq(self(suc(i)), self(i) + self.weight))

    def __call__(self, k=None, change=None):
        return self.table(
            *[(change or {}).get(x, x) for x in self.params], limits[self.i] if k is None else k)


def eqop(a, b, op):
    return P.both(a, b, op)


def as_eq(pr, x, y):
    a, b = D.data(pr)
    return P.link(P.identity_eq(x, a), pr, P.identity_eq(b, y)) if a != b or x == y else combine(P.identity_eq(x, a), pr, P.identity_eq(b, y))


def as_le(pr, x, y):
    return P.adjust(pr, x, y)


def rectify(pr, op, x, y):
    return as_eq(pr, x, y) if op == '=' else as_le(pr, x, y)


def merge(a, b, op):
    if op == '=':
        return eqop(a, b, add)
    return plus_bounds(a, b)


def step_at(rule, e, vs0):
    return rule.use(e, vs0)


def rolling(axes, k, n, f, initial, advance):
    """Derive f up to and including n by one bounded induction."""
    st = Statement([*guards(axes), (k, suc(n))], f)

    def line_at(z, fn):
        binding = [(a.sub(k, z), v) for a, v in st.view]
        if len(dict(binding)) != len(binding):
            raise ValueError('induction boundary aliases')
        e = Env(guards(axes), binding)
        lz = e.bound(z, suc(n), hyp(LT(z, suc(n))))
        pr = e.finish(fn(e, lz))
        for a, v in reversed(binding):
            table, xs = a.parts
            pr = rebind(v, intros([LT(v, cap), table.graph(xs, v)], pr))
        expected = W.sub(st.core, k, z)
        if expected != pr.f:
            raise ValueError(('induction target', pretty(f), show(expected, 7), show(pr.f, 7)))
        return intro(lz.f, pr)
    start = line_at(Z, lambda e, _: initial(e))
    goal = IF(LT(k, suc(n)), st.core)

    def step_(e, ls):
        lt = e.bound(k, n, use(at(D.pred, k, n), ls))
        le = e.bound(k, suc(n), lt_trans(lt, at(D.gt, n)))
        old = use(hyp(goal), le)
        for a in st.atoms:
            bound, data = e.proof(a)
            old = use(inst(old, e(a), bound), data)
        return advance(e, old)
    step = line_at(suc(k), step_)
    pr = induction(k, goal, start, step)
    return Rule(st, scope_close(guards(axes), pr))


def at_end(rule, k, n):
    axes = [x for x, b in rule.st.args if x != k]

    def finish(e):
        e.bound(n, suc(n), at(D.gt, n))
        return rule.use(e, {k: n})
    return prove(axes, replace(rule.ast, k, n), finish)


def integrate(rule, i, scans, upto=False):
    """Sum a checked equality or inequality by linearity and bounded induction."""
    op, a, b = rule.ast
    assert op in ('=', 'le')
    n = limits[i]
    axes = [j for j, _ in rule.st.args if j != i]
    assert (i, n) in rule.st.args

    def plan(t):
        # Return the prefix expression, a proof of zero and a proof of the step.
        for item in scans:
            s, d = (item if isinstance(item, tuple) else (item, {}))
            if s.i != i:
                continue
            w = s.weight
            for old, new in d.items():
                w = w.sub(old, new)
            if t == w:
                return s(i, d), lambda e: s.zero.use(e, d), lambda e: s.step.use(e, d)
        if not t.dep(i):
            return num(i) * t, lambda e: P.identity_eq(mul(Z, e(t)), Z), lambda e: P.identity_eq(
                mul(suc(i), e(t)), add(mul(i, e(t)), e(t)))
        if t.op == '+':
            f, l, r = plan(t.parts[0])
            g, u, v = plan(t.parts[1])
            return f + g, lambda e: eqop(l(e), u(e), add), lambda e: eqop(r(e), v(e), add)
        if t.op == '*' and any(not a.dep(i) for a in t.parts):
            c, z = t.parts
            if c.dep(i):
                c, z = z, c
            f, l, r = plan(z)

            def scale(p, e):
                return lift(p(e), lambda y: mul(e(c), y))
            return c * f, lambda e: scale(l, e), lambda e: scale(r, e)
        raise ValueError('no specified prefix table for ' + pretty(t))
    x, zx, sx = plan(a)
    y, zy, sy = plan(b)

    def base(e):
        left0 = as_eq(zx(e), e(x.sub(i, Z)), Z)
        right0 = as_eq(zy(e), e(y.sub(i, Z)), Z)
        same = trans(left0, flip(right0))
        return same if op == '=' else same_le(same)

    def step(e, old):
        eqx = as_eq(sx(e), e(x.sub(i, suc(i))), add(e(x), e(a)))
        eqy = as_eq(sy(e), e(y.sub(i, suc(i))), add(e(y), e(b)))
        added = merge(old, rule.use(e), op)
        if op == '=':
            return combine(eqx, added, flip(eqy))
        return right(flip(eqy), left(flip(eqx), added))
    proof = rolling(axes, i, n, (op, x, y), base, step)
    return proof if upto else at_end(proof, i, n)


def switch(axes, i, j, first, second, inner, outer, rect, k):
    """Exchange two finite summations. first is the sum in i at each j.
    second sums first in j. inner sums in j at each i. outer sums inner in i.
    rect is the sum in i of inner cut at k, with k <= the j-length.
    """
    assert limits[k] == suc(limits[j])
    assert first.i == outer.i == rect.i == i and second.i == inner.i == j
    assert first.weight == inner.weight
    # Compare sums of the prefix at zero and the rows' zero values.
    zpre = prove(axes + [i], eq(inner(Z), Z), lambda e: inner.zero.use(e))
    start = integrate(zpre, i, [(rect, {k: Z})])
    # Sum S_i(j+1)=S_i(j)+entry(i,j) over all rows i.
    rpre = prove(axes + [j, i], eq(inner(suc(j)), inner(j) + first.weight),
                   lambda e: inner.step.use(e))
    step = integrate(rpre, i, [(rect, {k: suc(j)}), (rect, {k: j}), first])

    def base(e):
        s = start.use(e)
        return trans(as_eq(s, e(rect(None, {k: Z})), Z), flip(second.zero.use(e)))

    def advance(e, old):
        return combine(step.use(e), eqop(old, refl(e(first())), add), flip(second.step.use(e)))
    ix = limits[j]
    rule = rolling(axes, j, ix, eq(rect(None, {k: j}), second(j)), base, advance)
    equal = at_end(rule, j, ix)
    # The full j-prefix is also the weight defining the outer sum.
    # Use a direct induction to identify the two copies with the same increments.
    def base2(e):
        return trans(outer.zero.use(e), flip(rect.zero.use(e, {k: ix})))

    def advance2(e, old):
        return combine(outer.step.use(e), eqop(old, refl(e(inner())), add), flip(rect.step.use(e, {k: ix})))
    rr = rolling(axes, i, limits[i], eq(outer(i), rect(i, {k: ix})), base2, advance2)
    full = at_end(rr, i, limits[i])
    return prove(axes, eq(outer(), second()), lambda e: trans(full.use(e), equal.use(e)))
