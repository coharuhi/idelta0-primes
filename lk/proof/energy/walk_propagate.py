"""One induction propagating a fixed linear combination of signed tests."""
from pieces import *
from pairednodes import locate
import linearorder as LO
from large_normal import setup_normal
import pairednodes as PN
from blocks_of_terms import choose_all
from typing import NamedTuple


def weights():
    # Endpoints. Then eight differences of translates and four square-minus-diagonal discrepancies.
    return [510, -512, -1024] + [v for k in [1] * 8 + [4, 2, 2, 10] for v in [k, -k]]


def signedvalues(xs):
    return [Signed(*xs[i:i + 2]) for i in range(0, len(xs), 2)]


def weighted_terms(xs):
    return [Signed(mul(numeral(abs(w)), z.p), mul(numeral(abs(w)), z.m)) for w, s in zip(weights(), signedvalues(xs)) for z in [(s if w > 0 else -s)]]


def price(errors):
    return total(nat(mul(numeral(abs(w)), twice(e))) for w, e in zip(weights(), errors)).p


def cost(loss, k, e):
    return add(loss, mul(k, e))


def tree0(i, k, y, v):
    return R(sums.address(60 + i, [k, y]), v)


def form0(xs, budget):
    return (total(weighted_terms(xs)) + nat(budget)).nonneg()


class Link(NamedTuple):
    parent: Signed
    left: Signed
    right: Signed
    fee: int

    def formula(self):
        return (2 * self.parent + nat(twice(self.fee)) - self.left - self.right).nonneg()

    def args(self):
        return [*sum(([s.p, s.m] for s in self[:3]), []), self.fee]

    def join(self, b):
        return Link(self.parent + b.parent, self.left + b.left, self.right + b.right, add(self.fee, b.fee))


def template(ts):
    return Link(*signedvalues(ts[:6]), ts[6])


def build():
    vars0 = vv(1350, 14)
    s = template(vars0)
    t = template(vars0[7:])
    op = vars0[-1]
    # Extend a local inequality by a second local inequality.
    f, g = map(hyp, [s.formula(), t.formula()])
    _, _, derive = setup_normal()
    goal = s.join(t)
    pf = derive(*reversed(D.data(hyp(goal.formula()))), f, g)
    merge = gens(vars0, intros([f.f, g.f], pf))
    a, b, d = s[:3]
    plus = LE(add(b.p, d.p), add(twice(a.p), twice(s.fee)))
    minus = LE(twice(a.m), add(add(b.m, d.m), twice(s.fee)))
    # A symbolic nonnegative weight includes the case of zero.
    factor = nat(op)
    y0 = Link(factor * a, factor * b, factor * d, mul(op, twice(s.fee)))
    raw = derive(*reversed(D.data(hyp(y0.formula()))), P.scale(op, hyp(plus)), P.scale(op, hyp(minus)))
    scale0 = gens([*vars0[:7], op], intros([plus, minus], raw))
    j, loss = vars0[7:9]
    low0 = cost(loss, j, s.fee)
    low1 = cost(loss, suc(j), s.fee)
    lh, rh = [hyp((term + nat(low0)).nonneg()) for term in (b, d)]
    want = a + nat(low1)
    step = Y.halve_le(derive(twice(want.m), twice(want.p), f, lh, rh))
    close = gens(vars0[:9], intros([f.f, lh.f, rh.f], step))
    return merge, scale0, close


def init0(path):
    sys.setrecursionlimit(30000)
    start(path)
    global n, u, k, y, l, r, a, b, d, v, s, t, Z, O, weights0, size, loss, caps, errors, values, lefts, rights, limits, ext
    n, u, k, y, l, r, a, b, d, v, s, t = vv(3300, 12)
    Z, O = W.Z, W.O
    PN.u, PN.Z = u, Z
    size = len(weights())
    loss = V(1350)
    caps, errors, values, lefts, rights = [vv(i, j) for i, j in [(1400, size), (1430, size), (1480, 2 * size), (1540, 2 * size), (1600, 2 * size)]]
    limits = [suc(caps[i // 2]) for i in range(size * 2)]
    ext = [n, u, loss, *caps, *errors]


def inputs(k, y, xs):
    return [tree0(i, k, y, z) for i, z in enumerate(xs)]


def target(k, budget):
    return every([(y, u), *zip(values, limits)], inputs(k, y, values), form0(values, budget))


def prove():
    br = hyp(PN.changegraph(branches(), PN.edge0))

    def props(i):
        limit = limits[i]
        cap = errors[i // 2]
        return [PN.changegraph(g, PN.edge0) for g in conditions(i + 37, limit, cap)]
    prem = [list(map(hyp, props(i))) for i in range(2 * size)]
    leaf = hyp(target(Z, loss))
    totalerr = price(errors)

    def invariant(t):
        return IF(LE(t, n), target(t, cost(loss, t, totalerr)))
    eq = flip(trans(lift(trans(pa(12, Z, totalerr), pa(9, totalerr)), lambda z: add(loss, z)), pa(1, loss)))
    base = intro(LE(Z, n), rw(eq, lambda v: target(Z, v), leaf))
    advance, scale0, close = build()
    print('templates', W.proofs, flush=True)
    more = hyp(LE(suc(k), n))
    lk = lt_le(at(D.gt, k), more)
    low = lt_trans(lk, at(D.gt, n))
    ly = hyp(LT(y, u))
    bs = [(y, u), *zip(values, limits)]
    current = list(map(hyp, inputs(suc(k), y, values)))
    lts = [hyp(LT(x, b)) for x, b in zip(values, limits)]
    old = use(hyp(invariant(k)), weak_lt(lk))

    def on_br(ll, lr, hit):
        def calc(bounds, terms):
            m = 2 * size
            lo = apply(many(old, (l, ll), *zip(lefts, bounds[:m])), *terms[:m])
            hi = apply(many(old, (r, lr), *zip(rights, bounds[m:])), *terms[m:])

            def local(i, sign):
                p = many(prem[i][1], (k, lk), (y, ly), (l, ll), (r, lr), (values[i], lts[i]), (lefts[i], bounds[i]), (rights[i], bounds[m + i]))
                return proj(apply(p, hit, current[i], terms[i], terms[m + i]), sign)
            print('previous', W.proofs, flush=True)
            data = None
            for i, wt in enumerate(weights()):
                pos = 2 * i + (wt < 0)
                neg = 2 * i + (wt > 0)
                pair0 = Link(*[Signed(xs[pos], xs[neg]) for xs in (values, lefts, rights)], errors[i])
                f = numeral(abs(wt))
                row = apply(at(scale0, *pair0.args(), f), local(pos, 1), local(neg, 0))
                item = Link(*[Signed(mul(f, x.p), mul(f, x.m)) for x in pair0[:3]], mul(f, twice(pair0.fee)))
                if data is None:
                    data = item, row
                else:
                    prev, proof = data
                    data = prev.join(item), apply(at(advance, *prev.args(), *item.args()), proof, row)
            print('terms', W.proofs, flush=True)
            final, step = data
            assert final.fee == totalerr
            return apply(at(close, *final.args(), k, loss), step, lo, hi)
        vals = [(xs[i], many(prem[i][0], (k, low), (z, lz))) for xs, z, lz in [(lefts, l, ll), (rights, r, lr)] for i in range(2 * size)]
        return choose_all(vals, calc)
    step = wrap_ex(many(br, (k, lk), (y, ly)), [l, r], on_br)
    print('step', W.proofs, flush=True)
    rule = intro(more.f, intro_all(bs, intros([g.f for g in current], step)))
    result = use(at(induction(k, invariant(k), base, rule), n), pa(15, n))
    hs = [br.f, *[pr.f for row in prem for pr in row], leaf.f]
    return gens(ext, intros(hs, result))


if __name__ == '__main__':
    init0(sys.argv[1])
    import emit_lk
    emit_lk.finish(sys.argv[1], prove())
