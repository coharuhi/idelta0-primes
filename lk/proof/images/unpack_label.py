"""Split sections and labels by division, and evaluate a single affine word."""
from tree_blocks import *


def address(m, a, b):
    return add(mul(m, b), a)


def rem(W0, c, a, b, t):
    p = V(220)
    n = add(a, mul(c, b))
    return Bex(p, suc(n), EQ(n, address(W0, t, p)))


def digits0(m, n, x):
    a, b = vv(655, 2)
    return Bex(a, m, Bex(b, n, EQ(x, address(m, a, b))))


def code(W0, c, x, t):
    a, b = vv(655, 2)
    return Bex(a, W0, Bex(b, W0, AND(EQ(x, address(W0, a, b)), rem(W0, c, a, b, t))))


def same(m, x, pm, a, b, la, p, e, h, le, q):
    eb = D.compare(pm, b, h, *D.under(m, x, pm, b, a, la, p), *D.under(m, x, pm, h, e, le, q))
    f = rw(flip(eb), lambda t: EQ(x, address(m, e, t)), q)
    return cancel_left(trans(flip(p), f), a, e), eb


def prove():
    m, n, x, c, a, b, u, v, r, s, e, h, i, j = vv(1770, 14)
    eq, adj, derive = setup_normal()
    pm = hyp(LT(W.Z, m))
    lt = hyp(LT(x, mul(n, m)))
    div = use(at(D.div, m), pm)

    def split0(lb, la, match):
        low = D.under(m, x, pm, b, a, la, match)[0]
        rev = hyp(LE(n, b))
        bad = le_le(adj(P.scale(m, rev), mul(n, m), mul(m, b)), low)
        small = prove_by_contra(rev.f, lt, bad)
        return intro_exists(digits0(m, n, x), [(a, la), (b, small)], match)
    val = wrap_ex(at(div, x), [b, a], split0)
    first = gen(n, intro_all([(x, mul(n, m))], val))
    size = mul(m, m)
    raw = inst(at(first, m), x, hyp(LT(x, size)))

    def word(la, lb, match):
        goal = Bex(u, m, code(m, c, x, u))

        def fill(li, lu, p):
            return intro_exists(goal, [(u, lu), (a, la), (b, lb)], pair(match, give(rem(m, c, a, b, u), i, li, p)))
        return wrap_ex(at(div, add(a, mul(c, b))), [i, u], fill)
    defined = intro_all([(x, size)], wrap_ex(raw, [a, b], word))
    lu, lv = hyp(LT(u, m)), hyp(LT(v, m))

    def identify(la, lb, left, le, lh, right):
        hit0, res0 = split(left)
        hit1, res1 = split(right)
        ea, eb = same(m, x, pm, a, b, la, hit0, e, h, le, hit1)
        eq0 = rw(flip(ea), lambda s: rem(m, c, s, b, v), rw(flip(eb), lambda t: rem(m, c, e, t, v), res1))

        def finish(li, p, lj, q):
            return same(m, add(a, mul(c, b)), pm, u, i, lu, p, v, j, lv, q)[0]
        return get(res0, i, lambda *ps: get(eq0, j, lambda *qs: finish(*ps, *qs)))
    h0, h1 = map(hyp, [code(m, c, x, u), code(m, c, x, v)])
    sole = wrap_ex(h0, [a, b], lambda *ps: wrap_ex(h1, [e, h], lambda *qs: identify(*ps, *qs)))
    unique = intro_all([(x, size), (u, m), (v, m)], intros([h0.f, h1.f], sole))
    return gen(m, intro(pm.f, pair(first, gen(c, pair(defined, unique)))))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
