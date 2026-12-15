"""Formulas for word operations. All operations in a proof are relational."""
from common import *
from row import many, by_cases
import polynomial as P


def init(path):
    setup(path)
    P.init()
    # write.sub is already cached. Doubling the wrapper consumes two C frames per binder.
    W.subst_lemma = cache(W.subst_lemma)


def plus(x, y):
    return ('+', x, y)


def times(x, y):
    return ('*', x, y)


def sq(x):
    return times(x, x)


def graph(q, k, x, y, z):
    i = add(mul(q, add(mul(q, z), y)), x)
    u = suc(twice(i))
    return R(q, u if k == '+' else suc(u))


def mark(q):
    return R(q, W.Z)


def guards(q, xs, g):
    for x in reversed(xs):
        g = Ball(x, q, g)
    return g


def vv(i, n):
    return list(map(V, range(i, i + n)))


def inputs(n):
    return vv(700, n)


def laws():
    x, y, z = inputs(3)
    a, m = plus, times
    return {'+0': (1, a(x, W.Z), x), '++': (1, a(x, x), W.Z),
       '+c': (2, a(x, y), a(y, x)), '+a': (3, a(a(x, y), z), a(x, a(y, z))),
       '*0': (1, m(x, W.Z), W.Z), '*1': (1, m(x, W.O), x),
       '*c': (2, m(x, y), m(y, x)), '*a': (3, m(m(x, y), z), m(x, m(y, z))),
       'd': (3, m(x, a(y, z)), a(m(x, y), m(x, z)))}


def flatten(*ts):
    steps = []

    def visit(t):
        if isinstance(t, int):
            return t
        k, x, y = t
        x, y = visit(x), visit(y)
        for op, a, b, v in steps:
            if (k, x, y) == (op, a, b):
                return v
        w = V(710 + len(steps))
        steps.append((k, x, y, w))
        return w
    outputs = list(map(visit, ts))
    return steps, outputs


def premise(q, variables, steps, f):
    return guards(q, variables + [w for *_, w in steps],
                  chain(*(graph(q, *s) for s in steps), f))


def ax(q):
    x, y, z, w = inputs(4)
    h = {'size': LT(W.O, q)}
    for k in '+*':
        g = graph(q, k, x, y, z)
        h[k + 't'] = guards(q, [x, y], Bex(z, q, g))
        h[k + 'u'] = guards(q, [x, y, z, w], chain(g, graph(q, k, x, y, w), EQ(z, w)))
    for name, (n, l, r) in laws().items():
        steps, outputs = flatten(l, r)
        h[name] = premise(q, inputs(n), steps, EQ(*outputs))
    h['inv'] = Ball(x, q, IF(-EQ(x, W.Z), Bex(y, q, graph(q, '*', x, y, W.O))))
    return h


def field(q):
    return conj(*ax(q).values())


def miss(q, c):
    x, = inputs(1)
    steps, (v,) = flatten(plus(sq(x), x))
    return premise(q, [x], steps, -EQ(v, c))


def good(q):
    c = V(735)
    return AND(field(q), Bex(c, q, AND(EQ(twice(c), q), miss(q, c))))


def cell(q, k, x, y, out):
    z = V(736)
    g = graph(q, k, x, y, z)
    return Ball(z, q, AND(IF(g, EQ(z, out)), IF(EQ(z, out), g)))


def table():
    two = twice(W.O)
    return {(k, x, y): cell(two, k, x, y, bit(k, x, y))
            for k in '+*' for x in [W.Z, W.O] for y in [W.Z, W.O]}


def bit(k, x, y):
    if k == '+':
        return W.Z if x == y else W.O
    return W.O if x == y == W.O else W.Z


def word(q, a, b):
    return add(mul(q, b), a)


def liftop(c, k, p, r):
    a, b = p
    u, v = r
    if k == '+':
        return plus(a, u), plus(b, v)
    d = times(b, v)
    return plus(times(a, u), times(c, d)), plus(plus(times(a, v), times(b, u)), d)


def local(q, c, k):
    a, b, u, v = inputs(4)
    steps, output = flatten(*liftop(c, k, (a, b), (u, v)))
    return premise(q, [a, b, u, v], steps, cell(mul(q, q), k, word(q, a, b), word(q, u, v), word(q, *output)))


def local_pair(q, c):
    return AND(local(q, c, '+'), local(q, c, '*'))


def rule(s):
    q, c = V(740), V(741)
    base = AND(EQ(s, twice(W.O)), conj(*table().values()))
    step = Bex(q, s, Bex(c, q, conj(EQ(s, mul(q, q)), mark(q), EQ(twice(c), q), local_pair(q, c))))
    return IF(mark(s), OR(base, step))


def prior(q, r):
    return dict(zip(ax(q), split(r, len(ax(q)))))


def doubled_eq(a, b, e):
    return tri(a, b, lambda h: reject(H(flip(e), twice_lt(h)), EQ(a, b)), lambda eq: eq,
               lambda h: reject(H(e, twice_lt(h)), EQ(a, b)))


def ends(p):
    return D.data(p)


def last(p):
    return ends(p)[1]


def first(p):
    return ends(p)[0]


def ne(e, neg):
    # A=B and B != C imply A != C
    z = last(neg)
    return rw(flip(e), lambda v: -EQ(v, z), neg)


def neflip(neg):
    a, b = ends(neg)
    return prove_by_contra(EQ(b, a), flip(hyp(EQ(b, a))), neg)
