"""A bounded graph for the exact binary logarithm, via arithmetic mask indices."""
from top_indices import *
from raised import growth_le
from precision import power
from top_numbering import power_dy

# A chart is a choice of four *numbers*. Its arithmetic reading formula
# is fixed. The conditions require it to number all dyadics through X.
class Chart:
    def __init__(self, X, first):
        h, n, m, g = self.vars = vv(first, 4)
        q, K, D0, A, N, T = dimensions(h, suc(X), W.O)
        self.X, self.A = X, A
        self.bounds = [(h, suc(limit(suc(X)))), (n, K), (m, D0), (g, D0)]
        self.index = indexing(K, n, D0, m, T, g)
        self.good = conj(LT(W.Z, A), *numbering(X, A, self.index))

    def mark(self, k, d):
        return conj(self.good, LT(k, self.A), self.index(k, d))

    def says(self, k, d):
        return nested(self.bounds, self.mark(k, d))

    def rules(self):
        return split(hyp(self.good), 5)


def log_graph(X, k):
    d = V(1260)
    return Bex(d, suc(X), conj(dy(d), LT(X, twice(d)), Chart(X, 1261).says(k, d)))


def top_power():
    X, d, u = vv(1250, 3)
    px = hyp(LT(W.Z, X))
    target = Bex(d, suc(X), AND(dy(d), LT(X, twice(d))))

    def above(lu, raw):
        big, du = split(raw)

        def half(_, e):
            # u < 2(X+1) and u=2d, whence d<=X.
            over = hyp(LE(suc(X), d))
            limit = le_le(D.add_r(over, suc(X)), D.plus_l(d, over))
            small = prove_by_contra(over.f, L(flip(e), lu), limit)
            mask = use(at(row.half, d), rw(flip(e), dy, du))
            return give(target, d, small, pair(mask, H(flip(e), big)))
        return get(Y.is_even(du, le_lt(use(pa(7, X), px), big)), d, half)
    return gen(X, intro(px.f, get(at(proj(previous('ceiling'), 0), X), u, above)))


def agreement(X, A, B):
    """Induct on dyadic d. All charts agree at d, and its index is below d."""
    d, k, j, r, s = vv(1270, 5)
    ap, az, atot, asolo, anext = A.rules()
    bp, bz, btot, bsolo, bnext = B.rules()

    def prop(d):
        return IF(LE(d, X), every([(k, A.A), (j, B.A)], [A.index(k, d), B.index(j, d)], AND(EQ(k, j), LT(k, d))))
    lk, lj = hyp(LT(k, A.A)), hyp(LT(j, B.A))

    def args(d):
        return hyp(A.index(k, d)), hyp(B.index(j, d))

    def wrap(d, p):
        return intro(LE(d, X), intro_all([(k, A.A), (j, B.A)], intros([a.f for a in args(d)], p)))
    O, Z = W.O, W.Z
    a, b = args(O)
    l1 = under(hyp(LE(O, X)))
    ka = law(asolo, O, l1, k, lk, Z, ap, a, az)
    jb = law(bsolo, O, l1, j, lj, Z, bp, b, bz)
    base = wrap(O, pair(trans(ka, flip(jb)), L(flip(ka), pa(6))))

    def double(u, du, prior):
        t = twice(u)
        a, b = args(t)
        small = hyp(LE(t, X))
        pu = proj(du, 0)
        lt = lt_le(add_pos_left(u, pu), small)
        lu = lt_trans(lt, at(D.gt, X))

        def read(lr, ar, ls, bs):
            e, low = split(law(prior, weak_lt(lt), r, lr, s, ls, ar, bs))
            lr1, ar1 = split(law(anext, u, lt, r, lr, du, ar))
            ls1, bs1 = split(law(bnext, u, lt, s, ls, du, bs))
            ka = law(asolo, t, under(small), k, lk, suc(r), lr1, a, ar1)
            jb = law(bsolo, t, under(small), j, lj, suc(s), ls1, b, bs1)
            below = le_lt(D.discard(r, u, low), add_pos_left(u, pu))
            return pair(combine(ka, lift(e, suc), flip(jb)), L(flip(ka), below))
        x = law(atot, u, lu, du)
        y = law(btot, u, lu, du)
        return wrap(t, get(x, r, lambda *ar: get(y, s, lambda *bs: read(*ar, *bs))))
    return dyadic(d, prop, base, double, 1276)


def read_log(X, k, p, chart, d, fn):
    def open_mask(ld, data):
        dd, high, seen = split(data, 3)

        def finish(*args):
            good, lk, hit = split(args[-1], 3)
            return fn(ld, dd, high, good, lk, hit)
        return wrap_ex(seen, chart.vars, finish)
    return get(p, d, open_mask)


def uniqueness():
    X, k, j, d, u = vv(1240, 5)
    A, B = Chart(X, 1280), Chart(X, 1284)
    cross = agreement(X, A, B)
    first, second = hyp(log_graph(X, k)), hyp(log_graph(X, j))

    def use_a(ld, dd, high, good, lk, hit):
        def use_b(lu, du, tall, ok, lj, read):
            small = last_le(ld)
            limit = last_le(lu)
            wrong = hyp(LT(d, u))
            longe = hyp(LT(u, d))
            ge = prove_by_contra(wrong.f, high, le_le(spacing(d, u, dd, du, wrong), limit))
            le = prove_by_contra(longe.f, tall, le_le(spacing(u, d, du, dd, longe), small))
            eq0 = D.anti(ge, le)
            there = rw(eq0, lambda t: B.index(j, t), read)
            compare = law(cross, d, dd, small, k, lk, j, lj, hit, there)
            same, low = split(cut(good, cut(ok, compare)))
            return pair(same, lt_le(low, small))
        return read_log(X, j, second, B, u, use_b)
    claim = read_log(X, k, first, A, d, use_a)
    return gens([X, k, j], intros([first.f, second.f], claim))


if __name__ == '__main__':
    main(lambda: pair(top_power(), uniqueness()))
