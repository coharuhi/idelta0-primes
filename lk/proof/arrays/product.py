"""One scalar curve, then the Cartesian square of an evaluation array."""
from field import *
from dataclasses import dataclass
import reuse, sys


def sq0(a):
    return mul(a, a)


def write_pair(base, lo, hi):
    return add(mul(base, hi), lo)


def product_pos(p):
    return L(pa(9, D.data(p)[1]), D.mul_l(p, p))


def packed(p, lo, hi):
    a, base = D.data(lo)
    b, _ = D.data(hi)
    return lt_le(H(flip(D.succmul(base, b)), D.add_l(mul(base, b), lo)), D.times_l(p, D.discard(b, base, hi)))


def unpacked(base, p, lim, v, lv, names, fn):
    # v < base^2 where the expression lim = base^2 can be nontrivial.
    a, b = names

    def got(_, la, eq0):
        low = D.under(base, v, p, b, a, la, eq0)[0]
        lb = prove_by_contra(LE(base, b), le_lt(low, H(lim, lv)), D.times_l(p, hyp(LE(base, b))))
        return fn(Parts(v, base, p, (a, b), (la, lb), eq0))
    return wrap_ex(at(use(at(D.div, base), p), v), [b, a], got)


@dataclass
class Parts:
    v: int
    base: int
    pos: Fact
    xs: tuple
    bounds: tuple
    eq: Fact

    def args(self):
        return list(zip(self.xs, self.bounds))

    def same(self, u):
        def span(p):
            return D.under(p.base, p.v, p.pos, p.xs[1], p.xs[0], p.bounds[0], p.eq)
        e = D.compare(self.pos, self.xs[1], u.xs[1], *span(self), *span(u))
        eq0 = combine(flip(self.eq), u.eq)
        align = lift(flip(e), lambda y: write_pair(self.base, u.xs[0], y))
        return cancel_left(trans(eq0, align), self.xs[0], u.xs[0]), e

    def together(self, u, l, r):
        return combine(self.eq, lift(r, lambda t: write_pair(self.base, self.xs[0], t)),
                       lift(l, lambda t: write_pair(self.base, t, u.xs[1])), flip(u.eq))


def assemble(p, a, b):
    v = write_pair(D.data(p)[1], D.data(a)[0], D.data(b)[0])
    return Parts(v, D.data(p)[1], p, (D.data(a)[0], D.data(b)[0]), (a, b), refl(v))


def exists_(pairs, f):
    for x, n in reversed(pairs):
        f = Bex(x, n, f)
    return f


def negzero(a):
    return prove_by_contra(EQ(suc(a), W.Z), H(hyp(EQ(suc(a), W.Z)), at(D.zgt, a)), pa(15, W.Z))


def inject(j, k, neq):
    e = EQ(suc(j), suc(k))
    return prove_by_contra(e, cancel_left(combine(pa(3, W.O, j), hyp(e), pa(3, k, W.O)), j, k), neq)


def choice(t, lt, left, right):
    return cases(use(at(D.last, t, n), lt), left(hyp(LT(t, n))), right(hyp(EQ(t, n))))


def exclude_last(t, l):
    return prove_by_contra(EQ(t, n), L(hyp(EQ(t, n)), l), pa(15, n))


class Array:
    def __init__(self, Y, rad, py, pr):
        self.Y, self.r, self.m = Y, rad, sq0(rad)
        self.py, self.pr, self.pm = py, pr, product_pos(pr)

    def prove(self):
        y, t, k, i, i1, x, z = vv(850, 7)

        def args(vs):
            d = {y: self.Y, t: q, k: q, i: self.m, i1: self.m, x: self.r, z: self.r}
            return [(v, d[v]) for v in vs]

        def context(vs):
            return {v: hyp(LT(v, m)) for v, m in args(vs)}
        a = self.hit
        ex = Bex(x, self.r, a(y, i, t, x))
        row = args([y, t, i])
        total = self.forward(y, t, i, context([y, t, i]), ex)
        self.total = intro_all(row, total)
        axis = [y, t, i, x, z]
        p0, p1 = hyp(a(y, i, t, x)), hyp(a(y, i, t, z))
        same = self.unique(y, t, i, x, z, context(axis), p0, p1)
        self.single = intro_all(args(axis), intros([p0.f, p1.f], same))
        ax = [y, t, k, x, z]
        ls = context(ax + [i, i1])
        ls[t] = hyp(LT(t, n))
        nej = hyp(-EQ(k, t))

        def close0(body, last=[]):
            return intro_all([(v, D.data(ls[v])[1]) for v in ax + last], intro(nej.f, body))

        def pair0(i):
            return AND(a(y, i, t, x), a(y, i, k, z))
        target = Bex(i, self.m, pair0(i))
        pre = self.backward(y, t, k, x, z, ls, nej, target)
        self.cover = close0(pre)
        ps = [hyp(pair0(w)) for w in [i, i1]]
        proof = self.identify(y, t, k, x, z, i, i1, ls, nej, *ps)
        self.only = close0(intros([p.f for p in ps], proof), [i, i1])
        return self

    def output(self):
        return pack(self.total, self.single, self.cover, self.only)


class Scalar(Array):
    def __init__(self):
        super().__init__(s, q, ps, pq)
        self.fwd, self.uniq, self.one, self.once, self.two, self.twice = split(curvelaws, 6)

    def curve(self, y, a, b, t, x):
        j = suc(t)
        f, g, h = vv(810, 3)
        return exists_([(v, q) for v in [f, g, h]], conj(graph(q, '*', j, b, f), graph(q, '+', a, f, g),
                                                      graph(q, '*', j, g, h), graph(q, '+', y, h, x)))

    def obs(self, y, a, b, t, x):
        return AND(IF(LT(t, n), self.curve(y, a, b, t, x)), IF(EQ(t, n), EQ(x, b)))

    def hit(self, y, i, t, x):
        a, b = vv(870, 2)
        return Bex(a, q, Bex(b, q, AND(EQ(i, write_pair(q, a, b)), self.obs(y, a, b, t, x))))

    def pieces(self, i, l, fn):
        return unpacked(q, pq, refl(self.m), i, l, vv(880, 2), fn)

    def project(self, y, I, t, x, p):
        a, b = vv(882, 2)

        def done(la, lb, g):
            eqn, obs = split(g)
            ea, eb = Parts(I.v, q, pq, (a, b), (la, lb), eqn).same(I)
            return rw(eb, lambda u: self.obs(y, I.xs[0], u, t, x), rw(ea, lambda u: self.obs(y, u, b, t, x), obs))
        return wrap_ex(p, [a, b], done)

    def include(self, y, I, t, x, pr):
        return intro_exists(self.hit(y, I.v, t, x), I.args(), pair(I.eq, pr))

    def regular(self, t, x, b, h, p):
        no = exclude_last(t, h)
        return pair(intro(h.f, p), intro(-no.f, absurd(hyp(-no.f), no, EQ(x, b))))

    def extra(self, y, I, t, e):
        a, b = I.xs
        bad = L(e, hyp(LT(t, n)))
        return pair(intro(LT(t, n), absurd(bad, pa(15, n), self.curve(y, a, b, t, b))), intro(e.f, refl(b)))

    def yq(self, y, ls):
        return y, lt_le(ls[y], side)

    def forward(self, y, t, i, ls, target):
        def known(I):
            def ordinary(h):
                tot = many(self.fwd, self.yq(y, ls), (suc(t), add_lt(h, W.O)), *I.args())
                x = V(884)

                def choose(l, p):
                    a = self.regular(t, x, I.xs[1], h, p)
                    return give(target, x, l, self.include(y, I, t, x, a))
                return get(tot, x, choose)

            def last(e):
                b = I.xs[1]
                return give(target, b, I.bounds[1], self.include(y, I, t, b, self.extra(y, I, t, e)))
            return choice(t, ls[t], ordinary, last)
        return self.pieces(i, ls[i], known)

    def unique(self, y, t, i, x, z, ls, p0, p1):
        def known(I):
            a = self.project(y, I, t, x, p0)
            b = self.project(y, I, t, z, p1)

            def ordinary(h):
                pr = many(self.uniq, self.yq(y, ls), (suc(t), add_lt(h, W.O)), *I.args(), (x, ls[x]), (z, ls[z]))
                return apply(pr, use(proj(a, 0), h), use(proj(b, 0), h))
            return choice(t, ls[t], ordinary, lambda e: trans(use(proj(a, 1), e), flip(use(proj(b, 1), e))))
        return self.pieces(i, ls[i], known)

    def backward(self, y, t, k, x, z, ls, nej, target):
        h = ls[t]
        ys = [self.yq(y, ls), (suc(t), add_lt(h, W.O))]

        def done(la, lb, p0, p1):
            I = assemble(pq, la, lb)
            l = self.include(y, I, t, x, self.regular(t, x, I.xs[1], h, p0))
            r = self.include(y, I, k, z, p1)
            return give(target, I.v, packed(pq, la, lb), pair(l, r))
        a, b = vv(886, 2)

        def ordinary(u):
            pair0 = many(self.two, *ys, (suc(k), add_lt(u, W.O)), (x, ls[x]), (z, ls[z]))
            ex = apply(pair0, negzero(t), negzero(k),
                     prove_by_contra(EQ(suc(t), suc(k)), flip(hyp(EQ(suc(t), suc(k)))), inject(k, t, nej)))

            def obtain(la, lb, pr):
                e, f = split(pr)
                return done(la, lb, e, self.regular(k, z, b, u, f))
            return wrap_ex(ex, [a, b], obtain)

        def last(e):
            pick = use(many(self.one, *ys, (z, ls[z]), (x, ls[x])), negzero(t))
            return get(pick, a, lambda l, pr: done(l, ls[z], pr, self.extra(y, assemble(pq, l, ls[z]), k, e)))
        return choice(k, ls[k], ordinary, last)

    def identify(self, y, t, k, x, z, i, i1, ls, nej, p0, p1):
        h = ls[t]
        ys = [self.yq(y, ls), (suc(t), add_lt(h, W.O))]

        def compare(I, J):
            d0 = self.project(y, I, t, x, proj(p0, 0))
            d1 = self.project(y, J, t, x, proj(p1, 0))
            f0 = self.project(y, I, k, z, proj(p0, 1))
            f1 = self.project(y, J, k, z, proj(p1, 1))
            gt, ht = use(proj(d0, 0), h), use(proj(d1, 0), h)

            def ordinary(u):
                pr = many(self.twice, *ys, (suc(k), add_lt(u, W.O)), (x, ls[x]), (z, ls[z]), *I.args(), *J.args())
                neq = prove_by_contra(EQ(suc(t), suc(k)), flip(hyp(EQ(suc(t), suc(k)))), inject(k, t, nej))
                coords = apply(pr, negzero(t), negzero(k), neq, gt, use(proj(f0, 0), u), ht, use(proj(f1, 0), u))
                return I.together(J, *split(coords))

            def last(e):
                zl, zr = use(proj(f0, 1), e), use(proj(f1, 1), e)
                pr = many(self.once, *ys, (z, ls[z]), (x, ls[x]), I.args()[0], J.args()[0])

                def shift(P, v, cond):
                    return rw(flip(v), lambda u: self.curve(y, P.xs[0], u, t, x), cond)
                same = apply(pr, negzero(t), shift(I, zl, gt), shift(J, zr, ht))
                return I.together(J, same, trans(flip(zl), zr))
            return choice(k, ls[k], ordinary, last)
        return self.pieces(i, ls[i], lambda I: unpacked(q, pq, refl(self.m), i1, ls[i1], vv(888, 2), lambda J: compare(I, J)))


class Square(Array):
    """Coordinate pairs, low half first, for location, curve and evaluation."""

    def __init__(self, a, level):
        super().__init__(sq0(a.Y), sq0(a.r), product_pos(a.py), product_pos(a.pr))
        self.old = a
        self.level = level
        self.sym = vv(900 + 6 * level, 6)

    def hit(self, y, i, t, x):
        a = self.old
        l, h, c, d, u, v = self.sym
        bounds = [a.Y, a.Y, a.m, a.m, a.r, a.r]
        return exists_(list(zip(self.sym, bounds)), conj(
            EQ(y, write_pair(a.Y, l, h)), EQ(i, write_pair(a.m, c, d)), EQ(x, write_pair(a.r, u, v)),
            a.hit(l, c, t, u), a.hit(h, d, t, v)))

    def include(self, Y, I, t, X, low, high):
        return intro_exists(self.hit(Y.v, I.v, t, X.v), Y.args() + I.args() + X.args(),
                            pack(Y.eq, I.eq, X.eq, low, high))

    def project(self, Y, I, t, X, hit):
        # The halves from one graph witness must equal the canonical halves
        # of all three inputs, even when two graph witnesses were chosen apart.
        keys = vv(966, 6)

        def done(*facts):
            sy, si, sx, low, high = split(facts[-1], 5)
            align = []
            for j, (P, e) in enumerate([(Y, sy), (I, si), (X, sx)]):
                at0 = 2 * j
                raw = Parts(P.v, P.base, P.pos, keys[at0:at0 + 2], facts[at0:at0 + 2], e)
                align.append(raw.same(P))

            def shift(index, pr):
                a, b, c = [e[index] for e in align]

                def f(y, i, x):
                    return self.old.hit(y, i, t, x)
                pr = rw(a, lambda v: f(v, keys[index + 2], keys[index + 4]), pr)
                pr = rw(b, lambda v: f(Y.xs[index], v, keys[index + 4]), pr)
                return rw(c, lambda v: f(Y.xs[index], I.xs[index], v), pr)
            return pair(shift(0, low), shift(1, high))
        return wrap_ex(hit, keys, done)

    def decode(self, ls, which, fn):
        a = self.old

        def rec(j, args):
            if j == len(which):
                return fn(*args)
            key, word = which[j]
            pos = {'y': a.py, 'i': a.pm, 'x': a.pr}[key]
            base = D.data(pos)[1]
            return unpacked(base, pos, refl(sq0(base)), word, ls[word], vv(940 + 2 * j, 2), lambda P: rec(j + 1, args + [P]))
        return rec(0, [])

    def forward(self, y, t, i, ls, target):
        a = self.old

        def known(Y, I):
            def each(d):
                return many(a.total, Y.args()[d], (t, ls[t]), I.args()[d])

            def got(lx, l):
                def out(lz, r):
                    X = assemble(a.pr, lx, lz)
                    return give(target, X.v, packed(a.pr, lx, lz), self.include(Y, I, t, X, l, r))
                return get(each(1), V(961), out)
            return get(each(0), V(960), got)
        return self.decode(ls, [('y', y), ('i', i)], known)

    def unique(self, y, t, i, x, z, ls, p0, p1):
        a = self.old

        def known(Y, I, X, Z):
            left = self.project(Y, I, t, X, p0)
            right = self.project(Y, I, t, Z, p1)

            def same(d):
                pr = many(a.single, Y.args()[d], (t, ls[t]), I.args()[d], X.args()[d], Z.args()[d])
                return apply(pr, proj(left, d), proj(right, d))
            return X.together(Z, same(0), same(1))
        return self.decode(ls, [('y', y), ('i', i), ('x', x), ('x', z)], known)

    def backward(self, y, t, k, x, z, ls, nej, target):
        a = self.old

        def known(Y, X, Z):
            def each(d):
                return use(many(a.cover, Y.args()[d], (t, ls[t]), (k, ls[k]), X.args()[d], Z.args()[d]), nej)

            def got(li, l):
                def out(lj, r):
                    I = assemble(a.pm, li, lj)
                    first = self.include(Y, I, t, X, proj(l, 0), proj(r, 0))
                    last = self.include(Y, I, k, Z, proj(l, 1), proj(r, 1))
                    return give(target, I.v, packed(a.pm, li, lj), pair(first, last))
                return get(each(1), V(961), out)
            return get(each(0), V(960), got)
        return self.decode(ls, [('y', y), ('x', x), ('x', z)], known)

    def identify(self, y, t, k, x, z, i, i1, ls, nej, p0, p1):
        a = self.old

        def known(Y, X, Z, I, J):
            def project(M, p):
                return (self.project(Y, M, t, X, proj(p, 0)), self.project(Y, M, k, Z, proj(p, 1)))
            pa0, pb0 = project(I, p0), project(J, p1)

            def side(P, d):
                return pair(proj(P[0], d), proj(P[1], d))

            def same(d):
                pr = many(a.only, Y.args()[d], (t, ls[t]), (k, ls[k]), X.args()[d], Z.args()[d], I.args()[d], J.args()[d])
                return apply(pr, nej, side(pa0, d), side(pb0, d))
            return I.together(J, same(0), same(1))
        return self.decode(ls, [('y', y), ('x', x), ('x', z), ('i', i), ('i', i1)], known)


def start(path, load=True):
    init(path)
    global n, q, s, pq, ps, side, curvelaws, field0
    n, s = vv(840, 2)
    q = suc(n)
    ps = hyp(LT(W.Z, s))
    side = hyp(LE(s, q))
    pq = at(D.zgt, n)
    field0 = hyp(field(q))
    if load:
        curvelaws = use(at(reuse.copy('curves'), q), field0)


def build(depth):
    a = Scalar().prove()
    for j in range(depth):
        a = Square(a, j).prove()
    return gens([n, s], intros([field0.f, ps.f, side.f], a.output()))


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(build(int(sys.argv[2])))
