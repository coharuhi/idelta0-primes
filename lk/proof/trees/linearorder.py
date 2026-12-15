"""Comparison of two approximate trees from pointwise domination on their leaves."""
from bitappend import *
from row import many
import sums, polynomial as P


def start(path):
    A.init0(path)
    global n, u, k, y, l, r, a, b, d, v, s, t, Z, O
    n, u, k, y, l, r, a, b, d, v, s, t = vv(3300, 12)
    Z, O = sums.Z, sums.O = W.Z, W.O


def edge(k, y, l, r):
    return R(sums.address(22, [k, y, l, r]), W.Z)


def tree(i, k, y, v):
    return R(sums.address(23 + i, [k, y]), v)


def pairlaw(x, p, q, e):
    return AND(LE(twice(x), add(add(p, q), twice(e))), LE(add(p, q), add(twice(x), twice(e))))


def every(pairs, fs, out):
    goal = chain(*fs, out)
    for x, bound in reversed(pairs):
        goal = Ball(x, bound, goal)
    return goal


def branches():
    return Ball(k, n, Ball(y, u, Bex(l, u, Bex(r, u, edge(k, y, l, r)))))


def available(i, limit):
    return Ball(k, suc(n), Ball(y, u, Bex(a, limit, tree(i, k, y, a))))


def point(k, limit):
    return [(suc(k), y, a), (k, l, b), (k, r, d)]


def local(i, limit, e):
    table = point(k, limit)
    return every([(k, n), (y, u), (l, u), (r, u), *[(h, limit) for _, _, h in table]],
        [edge(k, y, l, r), *[tree(i, f, g, h) for f, g, h in table]], pairlaw(a, b, d, e))


def conditions(i, limit, e):
    return [available(i, limit), local(i, limit, e)]


def prove():
    alpha, beta, A0, B0, e, f, loss = vv(3312, 7)
    weights = add(mul(alpha, e), mul(beta, f))

    def cost(j):
        return add(loss, mul(j, weights))

    def at0(j, budget):
        return every([(y, u), (a, A0), (v, B0)], [tree(0, j, y, a), tree(1, j, y, v)],
               LE(mul(alpha, a), add(mul(beta, v), budget)))

    def step(j):
        return at0(j, cost(j))

    def invariant(j):
        return IF(LE(j, n), step(j))
    assumptions = [branches(), *conditions(0, A0, e), *conditions(1, B0, f), at0(Z, loss)]
    children, f0, f1, g0, g1, initial = map(hyp, assumptions)
    rev = flip(P.identity_eq(cost(Z), loss))
    base = intro(LE(Z, n), rw(rev, lambda m: at0(Z, m), initial))
    more = hyp(LE(suc(k), n))
    lk = lt_le(at(D.gt, k), more)
    previous = use(hyp(invariant(k)), weak_lt(lk))
    ly, la, lv = hyp(LT(y, u)), hyp(LT(a, A0)), hyp(LT(v, B0))
    fa = hyp(tree(0, suc(k), y, a))
    gv = hyp(tree(1, suc(k), y, v))

    def combine0(ll, lr, br):
        def calc(lb, ld, ls, lt, F0, F1, G0, G1):
            pairs = [(k, lk), (y, ly), (l, ll), (r, lr)]
            top = proj(apply(many(f1, *pairs, (a, la), (b, lb), (d, ld)), br, fa, F0, F1), 0)
            end = proj(apply(many(g1, *pairs, (v, lv), (s, ls), (t, lt)), br, gv, G0, G1), 1)
            lo = apply(many(previous, (l, ll), (b, lb), (s, ls)), F0, G0)
            hi = apply(many(previous, (r, lr), (d, ld), (t, lt)), F1, G1)
            start = P.scale(alpha, top)
            middle = P.plus(lo, hi, pa(15, mul(alpha, twice(e))))
            final = P.plus(P.scale(beta, end), pa(15, twice(cost(k))), pa(15, mul(alpha, twice(e))))
            start = P.adjust(start, twice(mul(alpha, a)), D.data(middle)[1])
            middle = P.adjust(middle, D.data(start)[0], D.data(final)[1])
            result = le_le(start, le_le(middle, final))
            return Y.halve_le(P.adjust(result, twice(mul(alpha, a)), twice(add(mul(beta, v), cost(suc(k))))))

        def input0(tab, x, lx):
            return many(tab, (k, lt_trans(lk, at(D.gt, n))), (x, lx))

        def gather(i, bs, values):
            if i >= 4:
                return calc(*bs, *values)
            h, tab, x, lx = [(b, f0, l, ll), (d, f0, r, lr), (s, g0, l, ll), (t, g0, r, lr)][i]
            return get(input0(tab, x, lx), h, lambda lh, data: gather(i + 1, [*bs, lh], [*values, data]))
        return gather(0, [], [])
    next0 = wrap_ex(many(children, (k, lk), (y, ly)), [l, r], combine0)
    advance = intro(more.f, intro_all([(y, u), (a, A0), (v, B0)], intros([fa.f, gv.f], next0)))
    result = induction(k, invariant(k), base, advance)
    return gens([n, u, A0, B0, e, f, alpha, beta, loss], intros(assumptions, result))


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(prove())
