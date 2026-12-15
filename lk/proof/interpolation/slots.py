"""Small formulas for equations between field-valued digits of packed words."""
from algebra import *
from fieldlevel import transport
from curves import bindwords
from tape import closure, bl, A0
import reuse


def init_slots(path):
    global h, q, U, m, K, Z, O, read, initial, update, single, total, axioms, source, frame
    init(path)
    bl.setup()
    h, q, U, m = bl.h, bl.B, bl.U, bl.VV
    Z, O, K = W.Z, W.O, bl.K
    A0.h, A0.B, A0.U, A0.m = h, q, U, m
    A0.Z, A0.O = Z, O
    import smooth as S
    S.Z, S.O, S.a, S.c, S.k = Z, O, V(240), V(241), V(242)
    read = bl.read
    frame = givens(reuse.copy('tape'))
    initial, update, single, total = split(frame, 4)
    axioms = prior(q, hyp(field(q)))


def givens(source):
    return apply(at(source, h, q, U, m), *map(hyp, A0.conditions()))


def theorem(p):
    return closure(intro(field(q), p))


def unpacked(name):
    return use(givens(reuse.copy(name)), hyp(field(q)))


def bounds(*args):
    return [(x, hyp(LT(x, b))) for x, b in args]


def arg(t, b):
    return t, hyp(LT(t, b))


def code(t):
    return arg(t, K)


def alphabet(t):
    return arg(t, q)


def slot(t):
    return arg(t, suc(h))


def present(t, i, idx):
    return many(total, code(t), (i, idx))


def unique(t, i, idx, x, y, dx, dy):
    return apply(many(single, code(t), (i, idx), x, y), dx, dy)


def close(vs, p, pre=()):
    return intro_all(vs, intros(pre, p))


def diagram(l, r):
    # A pair is a digit address. Triples denote field operations.
    places = {}
    ops = []

    def walk(v):
        if isinstance(v, int):
            return v
        if len(v) == 2:
            if v not in places:
                places[v] = V(900 + len(places))
            return places[v]
        k, x, y = v
        a, b = walk(x), walk(y)
        w = V(910 + len(ops))
        ops.append((k, a, b, w))
        return w
    x, y = walk(l), walk(r)
    vs = list(places.values()) + [v for *_, v in ops]
    rows = [read(a, i, v) for (a, i), v in places.items()] + [graph(q, *s) for s in ops]
    return bindwords(q, vs, conj(*rows, EQ(x, y))), list(places), ops, x, y


def rel(l, r):
    return diagram(l, r)[0]


def eq(i, x, y):
    return rel((x, i), (y, i))


def edge(i, P, A, t):
    return rel((A, suc(i)), plus((P, suc(i)), times(t, (A, i))))


def trace(P, t, A, k):
    i = V(920)
    return AND(eq(Z, A, P), Ball(i, k, edge(i, P, A, t)))


def pre(n, P, Q):
    i = V(921)
    return Ball(i, n, eq(i, P, Q))


class Words(Pool):
    def __init__(self, indices, params=()):
        super().__init__(q, axioms, [alphabet(t) for t in params])
        self.indices = dict(indices)
        self.digits = {}

    def digit(self, pair_):
        if pair_ not in self.digits:
            m, i = pair_
            self.digits[pair_] = self.bind(None, present(m, i, self.indices[i]))
        return self.digits[pair_][0]

    def data(self, l, r):
        f, ps, ops, x, y = diagram(l, r)
        env = {V(900 + i): self.digit(s) for i, s in enumerate(ps)}
        rows = [self.digits[s][1] for s in ps]
        for k, a, b, w in ops:
            t = env[w] = (k, env.get(a, a), env.get(b, b))
            rows.append(self.graph(t))
        return f, ps, ops, x, y, env, rows

    def write(self, l, r, e):
        f, ps, ops, x, y, env, rows = self.data(l, r)
        return intro_exists(f, self.args(*env.values()), pack(*rows, e))

    def extract(self, l, r, p):
        f, ps, ops, x, y, env, rows = self.data(l, r)
        assert f == p.f
        names = vv(930, len(env))
        values = dict(zip(env, names))

        def go(*args):
            bs = dict(zip(env, args[:-1]))
            *facts, result = split(args[-1], len(env) + 1)
            es = {}
            for j, (a, i) in enumerate(ps):
                v = V(900 + j)
                es[v] = unique(a, i, self.indices[i], self.arg(env[v]), (values[v], bs[v]), rows[j], facts[j])
            for j, (k, a, b, w) in enumerate(ops):
                g = transport(q, k, es.get(a, refl(a)), es.get(b, refl(b)), values[w], facts[len(ps) + j], False)
                es[w] = apply(many(axioms[k + 'u'], *self.args(env.get(a, a), env.get(b, b), env[w]),
                                (values[w], bs[w])), rows[len(ps) + j], g)
            return combine(es.get(x, refl(x)), result, flip(es.get(y, refl(y))))
        return wrap_ex(p, names, go)

    def same(self, i, P, Q, p):
        return self.extract((P, i), (Q, i), p)

    def write_same(self, i, P, Q, e):
        return self.write((P, i), (Q, i), e)

    def step(self, i, P, A, t, proof):
        return self.extract((A, suc(i)), plus((P, suc(i)), times(t, (A, i))), proof)

    def attach(self, m, i, x, dx):
        v = self.digit((m, i))
        return unique(m, i, self.indices[i], self.arg(v), self.arg(x), self.digits[m, i][1], dx)


def relabel(p, l, r, changed, keep):
    f, places, ops, x, y = diagram(l, r)
    vs = vv(950, len(places) + len(ops))
    assert p.f == f

    def go(*args):
        *ls, body = args
        rows = list(split(body, len(vs) + 1))
        for j, (a, i) in enumerate(places):
            if a in changed:
                rows[j] = keep(i, vs[j], ls[j], rows[j])

        def ren(t):
            if isinstance(t, int):
                return t
            if len(t) == 2:
                return (changed.get(t[0], t[0]), t[1])
            return (t[0], ren(t[1]), ren(t[2]))
        return intro_exists(rel(ren(l), ren(r)), list(zip(vs, ls)), pack(*rows))
    return wrap_ex(p, vs, go)
