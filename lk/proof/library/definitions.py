"""Finite abbreviation elimination for the ordinary LK writer.

A predicate is a bounded formula with named argument places. A function
is available only on its declared box, with proofs of totality and
functionality on that box. Open hypotheses remain in the sequent.
No symbol introduced in this file occurs in the checker language.
"""
from algebra import *
from dataclasses import dataclass


def require(test, reason):
    if not test:
        raise ValueError(reason)


def bounded(f):
    op, x, y = W.expr[abs(f)]
    if op in ('<', '=', 'R'):
        return True
    if op == '|':
        return bounded(x) and bounded(y)
    if op != 'E' or y >= 0:
        return False
    tag, l, r = W.expr[-y]
    if tag != '|' or l >= 0:
        return False
    test, v, t = W.expr[-l]
    return test == '<' and x == v and not W.masks[t] & W.masks[x] and bounded(r)


class Predicate:
    """Simultaneous instantiation through reserved, distinct placeholders."""

    def __init__(self, name, arity, formula, parameters=()):
        self.name = name
        self.args = vv(3300, arity)
        self.body = formula(*self.args)
        require(bounded(self.body), name + ' requires a bounded definition')
        self.reserved = sum(W.masks[x] for x in self.args)
        params = 0
        for t in parameters:
            params |= W.masks[t]
        require(not self.reserved & params, 'definition parameter overlap')
        require(not W.masks[abs(self.body)] & ~(params | self.reserved), 'undeclared free parameter in ' + name)

    def __call__(self, *args):
        require(len(self.args) == len(args), 'predicate arity')
        f = self.body
        for x, t in zip(self.args, args):
            require(not self.reserved & W.masks[t], 'reserved argument')
            f = W.sub(f, x, t)
        return f


def peel(f, box):
    xs = []
    for b in box:
        require(f < 0 and W.expr[-f][0] == 'E', 'missing universal')
        _, x, body = W.expr[-f]
        require(body < 0 and W.expr[-body][:2] == ('|', -LT(x, b)), 'incorrect input bound')
        f = W.expr[-body][2]
        xs.append(x)
    require(len(set(xs)) == len(xs), 'repeated formal argument')
    return xs, f


@dataclass(frozen=True)
class Function:
    name: str
    box: tuple
    bound: int
    rel: Predicate
    total: Fact
    unique: Fact

    def __post_init__(self):
        xs, r = peel(self.total.f, self.box)
        require(r > 0 and W.expr[r][0] == 'E', 'missing result')
        y = W.expr[r][1]
        require(y not in xs and r == Bex(y, self.bound, self.rel(*xs, y)), 'incorrect existence clause')
        vs, f = peel(self.unique.f, (*self.box, self.bound, self.bound))
        a, b = vs[-2:]
        expected = chain(self.rel(*vs[:-2], a), self.rel(*vs[:-2], b), EQ(a, b))
        require(f == expected, 'incorrect uniqueness clause')

    def __call__(self, *args):
        require(len(args) == len(self.box), 'function arity')
        return (self.name, *args)


class Language:
    def __init__(self):
        self.functions = {}

    def register(self, fn):
        require(fn.name not in self.functions, 'duplicate function')
        self.functions[fn.name] = fn
        return fn

    def layout(self, x, y):
        """Postorder with one slot per occurrence, stable under substitution.
        The writer can still share a witness for repeated calls internally."""
        plan = []

        def flatten(t):
            if isinstance(t, int):
                require(not W.masks[t] & (((1 << 200) - 1) << 2600), 'reserved equation variable')
                return t
            fn = self.functions[t[0]]
            require(len(fn.box) == len(t) - 1, 'incorrect arity in expression')
            args = [flatten(z) for z in t[1:]]
            require(len(plan) < 200, 'out of local equation labels')
            w = V(2600 + len(plan))
            plan.append((t, fn, w, args, fn.rel(*args, w)))
            return w
        l, r = flatten(x), flatten(y)
        f = conj(*(g for *_, g in plan), EQ(l, r))
        for _, fn, w, _, _ in reversed(plan):
            require(not (W.masks[w] & W.masks[fn.bound]), 'self bound')
            f = Bex(w, fn.bound, f)
        return f, plan, l, r

    def equation(self, x, y):
        return self.layout(x, y)[0]


class Scope(Pool):
    """Local names for bounded results. finish discharges all witnesses."""

    def __init__(self, lang, q, axioms, known=(), start=2100):
        super().__init__(q, axioms, (), start)
        self.lang = lang
        self.known = {}
        for p in known:
            self.provide(p)

    def provide(self, p):
        require(p.f > 0 and W.expr[p.f][0] == '<', 'expected a bound')
        x, b = ends(p)
        self.known[x, b] = p
        if b == self.q:
            self.bounds[x] = p
        return p

    def bound(self, t, b):
        x = self.val(t)
        if b == self.q and x in self.bounds:
            return self.bounds[x]
        if (x, b) in self.known:
            return self.known[x, b]
        # An absent bound becomes an open hypothesis. The final closure
        # and the independent checker will reject any undischarged use.
        return self.provide(hyp(LT(x, b)))

    def args_for(self, t):
        fn = self.lang.functions[t[0]]
        return [(self.val(a), self.bound(a, b)) for a, b in zip(t[1:], fn.box)]

    def key_for(self, t):
        if t[0] in ('+', '*'):
            return self.ring(t)
        return (t[0], *(self.val(z) for z in t[1:]))

    def graph(self, t):
        self.val(t)
        return self.graphs[self.key_for(t)]

    def val(self, t):
        if isinstance(t, int):
            return t
        t = self.key_for(t)
        if t in self.names:
            return self.names[t]
        fn = self.lang.functions[t[0]]
        require(len(fn.box) == len(t) - 1, 'function arity')
        args = self.args_for(t)
        ex = many(fn.total, *args)
        require(self.next < 2600, 'out of witness labels')
        v = V(self.next)
        self.next += 1
        g = fn.rel(*(x for x, _ in args), v)
        require(W.sub(W.expr[ex.f][2], W.expr[ex.f][1], v) == AND(LT(v, fn.bound), g),
                'function expansion disagrees with existence proof')
        self.provide(hyp(LT(v, fn.bound)))
        self.rec.append((ex, v))
        self.names[t] = v
        self.graphs[t] = hyp(g)
        if t[0] in ('+', '*'):
            self.read[v] = t
        return v

    def arg(self, t):
        return self.val(t), self.bound(t, self.q)

    def recognize(self, t, w, lw, g):
        fn = self.lang.functions[t[0]]
        v = self.val(t)
        return apply(many(fn.unique, *self.args_for(t), (v, self.bound(t, fn.bound)), (w, lw)),
                     self.graph(t), g)

    def write(self, x, y, e):
        f, plan, l, r = self.lang.layout(x, y)
        require(e.f == EQ(self.val(x), self.val(y)), 'wrong equation result')
        return intro_exists(f, [(self.val(t), self.bound(t, fn.bound)) for t, fn, *_ in plan],
                            pack(*(self.graph(t) for t, *_ in plan), e))

    def read_eq(self, x, y, p):
        f, plan, l, r = self.lang.layout(x, y)
        require(p.f == f, 'wrong equation source')
        if not plan:
            return p
        for t, *_ in plan:
            self.val(t)
        names = vv(2850, len(plan))

        def go(*args):
            *rows, e = split(args[-1], len(plan) + 1)
            env = {}
            for (t, fn, node, refs, _), w, lw, g in zip(plan, names, args, rows):
                actual = [last(env[c]) if c in env else c for c in refs]
                for j, c in enumerate(refs):
                    if c not in env:
                        continue

                    def change(z):
                        return fn.rel(*actual[:j], z, *actual[j + 1:], w)
                    g = rw(flip(env[c]), change, g)
                    actual[j] = first(env[c])
                env[node] = self.recognize(t, w, lw, g)
            return combine(env[l] if l in env else refl(l), e, flip(env[r] if r in env else refl(r)))
        return wrap_ex(p, names, go)

    def ring(self, x):
        if isinstance(x, int):
            return self.term(x)
        if x[0] in ('+', '*'):
            return (x[0], self.ring(x[1]), self.ring(x[2]))
        return self.val(x)

    def calc(self, x, y, *rules):
        """Prove x=y by rewriting named values, then field arithmetic."""
        table = {first(r): r for r in rules if first(r) != last(r)}
        memo = {}

        def reduce(t, stack=frozenset()):
            v = self.val(t)
            if v in memo:
                return memo[v]
            if v in table:
                require(v not in stack, 'cyclic local equality')
                eq = table[v]
                p = trans(eq, reduce(self.term(last(eq)), stack | {v}))
            elif not isinstance(t, int) and t[0] in ('+', '*'):
                a, b = reduce(t[1], stack), reduce(t[2], stack)
                p = self.equal(t[0], a, b)
            else:
                p = refl(v)
            memo[v] = p
            return p
        l, r = reduce(self.ring(x)), reduce(self.ring(y))
        return combine(l, self.eq(self.normend(l), self.normend(r)), flip(r))

    def establish(self, x, y, *rules):
        return self.write(x, y, self.calc(x, y, *rules))

    def take(self, proof, bound):
        """Open an arbitrary bounded choice in this local context."""
        require(self.next < 2600, 'out of witness labels')
        v = V(self.next)
        self.next += 1
        require(proof.f > 0 and W.expr[proof.f][0] == 'E', 'expected a witness')
        _, x, b = W.expr[proof.f]
        inst_ = W.sub(b, x, v)
        require(inst_ < 0 and W.expr[-inst_][:2] == ('|', -LT(v, bound)), 'incorrect witness bound')
        self.rec.append((proof, v))
        lv = self.provide(hyp(LT(v, bound)))
        return v, lv, hyp(-W.expr[-inst_][2])

    def branch(self, *bounds):
        """Reuse earlier choices. New witnesses stay local to this subproof."""
        s = Scope(self.lang, self.q, self.h, start=self.next)
        for key in ('names', 'read', 'graphs', 'memo', 'known', 'bounds'):
            setattr(s, key, getattr(self, key).copy())
        for p in bounds:
            s.provide(p)
        return s

    def through(self, x, p, y, *rules):
        """Use p as the middle equality after rewriting the two ends."""
        return combine(self.calc(x, first(p), *rules), p, self.calc(last(p), y, *rules))


def rebind(proof, *box):
    """Rename a guarded universal prefix using elimination and introduction."""
    args = [(x, hyp(LT(x, b))) for x, b in box]
    return intro_all(box, many(proof, *args))


class Least:
    """Bounded minimization, proved afresh for a supplied bounded predicate."""

    def __init__(self, test):
        self.test = test
        self.earlier = V(3502)
        require(bounded(test(self.earlier)), 'unbounded search predicate')

    def at(self, x):
        y = self.earlier
        return AND(self.test(x), Ball(y, x, -self.test(y)))

    def single(self, x, y, px, py):
        def clash(left, right, small, less):
            return absurd(proj(left, 0), inst(proj(right, 1), small, less), EQ(x, y))
        return tri(x, y, lambda lt: clash(px, py, x, lt), lambda e: e,
                   lambda lt: clash(py, px, y, lt))

    def choose(self, b, exists, w):
        k, x, y = V(3503), V(3504), self.earlier
        target = Bex(w, b, self.at(w))
        test = self.test

        def none(t):
            return Ball(x, t, IF(LT(x, b), -test(x)))

        def general(t, p):
            return gen(x, intros([LT(x, t), LT(x, b)], p))
        start = general(W.Z, absurd(hyp(LT(x, W.Z)), pa(5, x), -test(x)))
        prev = hyp(none(k))
        lx = hyp(LT(x, b))
        lt = hyp(LT(y, x))
        small = use(inst(prev, y, H(hyp(EQ(x, k)), lt)), lt_trans(lt, lx))
        top = pair(hyp(test(x)), gen(y, intro(lt.f, small)))
        bad = prove_by_contra(test(x), give(target, x, lx, top), hyp(-target))
        step = cases(use(at(D.last, x, k), hyp(LT(x, suc(k)))),
                   use(inst(prev, x, hyp(LT(x, k))), lx), bad)
        full = at(induction(k, none(k), start, general(suc(k), step)), b)
        a = V(3505)

        def got(la, p):
            require(p.f == test(a), 'wrong predicate in search')
            return prove_by_contra(-target, p, use(inst(full, a, la), la))
        return get(exists, a, got)
