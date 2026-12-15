"""Small PA-minus derivations used by the block proof."""
import write as W
from write import *


def pa(i, x=None, y=None, z=None):
    o, u = W.Z, W.O
    x = x or o
    y = y or o
    z = z or o
    F = {
      1: lambda: EQ(add(x, o), x),
      2: lambda: EQ(add(add(x, y), z), add(x, add(y, z))),
      3: lambda: EQ(add(x, y), add(y, x)),
      5: lambda: OR(EQ(o, x), LT(o, x)),
      6: lambda: LT(o, u),
      7: lambda: IF(LT(o, x), OR(EQ(u, x), LT(u, x))),
      8: lambda: IF(LT(x, y), LT(add(x, z), add(y, z))),
      9: lambda: EQ(mul(x, o), o),
      10: lambda: EQ(mul(x, u), x),
      11: lambda: EQ(mul(mul(x, y), z), mul(x, mul(y, z))),
      12: lambda: EQ(mul(x, y), mul(y, x)),
      13: lambda: IF(AND(LT(x, y), LT(o, z)), LT(mul(x, z), mul(y, z))),
      14: lambda: EQ(mul(x, add(y, z)), add(mul(x, y), mul(x, z))),
      15: lambda: -LT(x, x),
      16: lambda: IF(AND(LT(x, y), LT(y, z)), LT(x, z)),
      17: lambda: OR(LT(x, y), OR(EQ(x, y), LT(y, x))),
    }[i]()
    raw = fact(F, line('pa', i, x, y, z))
    if i not in (5, 7):
        return raw
    p = hyp(LT(o, x))
    a = use(raw, p) if i == 7 else raw
    l = u if i == 7 else o
    q = rw(hyp(EQ(l, x)), lambda v: -LT(v, l), pa(15, l))
    bad = LT(x, l)
    r = cut(pa(15, l), contrapose(lt_trans(hyp(LT(l, x)), hyp(bad)), bad))
    s = cases(a, q, r)
    return intro(p.f, s) if i == 7 else s


def tri(x, y, l, m, r):
    a, b, c = LT(x, y), EQ(x, y), LT(y, x)
    return cases(pa(17, x, y), l(hyp(a)), cases(hyp(OR(b, c)), m(hyp(b)), r(hyp(c))))


def lt_trans(p, q):
    _, x, y = W.expr[p.f]
    _, _, z = W.expr[q.f]
    return use(pa(16, x, y, z), pair(p, q))


def contra(p, q, g):
    _, x, _ = W.expr[p.f]
    return absurd(lt_trans(p, q), pa(15, x), g)


def add_lt(p, z):
    _, x, y = W.expr[p.f]
    return use(pa(8, x, y, z), p)


def next_gt(x):
    p = add_lt(pa(6), x)
    p = rw(pa(3, W.Z, x), lambda t: LT(t, add(W.O, x)), p)
    p = rw(pa(1, x), lambda t: LT(t, add(W.O, x)), p)
    return rw(pa(3, W.O, x), lambda t: LT(x, t), p)


def znext(x):
    g = LT(W.Z, suc(x))
    return tri(W.Z, x, lambda l: lt_trans(l, next_gt(x)),
        lambda e: rw(flip(e), lambda y: LT(y, suc(x)), next_gt(x)),
        lambda r: absurd(r, pa(5, x), g))


def predlt(x, y, p):
    # x+1 < y+1 implies x<y.
    g = LT(x, y)
    return tri(x, y, lambda l: l,
        lambda e: absurd(rw(e, lambda a: LT(suc(a), suc(y)), p), pa(15, suc(y)), g),
        lambda r: contra(p, add_lt(r, W.O), g))


def gap(x, y, p):
    # From x<y prove not y<x+1, by taking a positive difference.
    z = V(77)
    d = IF(LT(x, y), Bex(z, suc(y), EQ(add(x, z), y)))
    diff = use(fact(d, line('pa', 4, x, y, z)), p)

    def got(_, e):
        g = -LT(y, suc(x))

        def positive(pos):
            def bad(small):
                return absurd(small, use(pa(7, z), pos), g)

            def same(s):
                a = rw(s, lambda i: EQ(add(x, i), y), e)
                return rw(a, lambda u: -LT(u, suc(x)), pa(15, suc(x)))

            def more(s):
                a = add_lt(s, x)
                a = rw(pa(3, W.O, x), lambda u: LT(u, add(z, x)), a)
                a = rw(pa(3, z, x), lambda u: LT(suc(x), u), a)
                a = rw(e, lambda u: LT(suc(x), u), a)
                t = hyp(-g)
                return cut(pa(15, suc(x)), contrapose(lt_trans(a, t), -g))
            return tri(z, W.O, bad, same, more)

        def zero(s):
            a = rw(flip(s), lambda i: EQ(add(x, i), y), e)
            a = trans(flip(pa(1, x)), a)
            return absurd(rw(a, lambda u: LT(u, y), p), pa(15, y), g)
        return tri(W.Z, z, positive, zero, lambda r: absurd(r, pa(5, z), g))
    return get(diff, z, got)


def basics():
    x, y = V(71), V(72)
    p = hyp(LT(suc(x), suc(y)))
    pred = gens([x, y], intro(p.f, predlt(x, y, p)))
    p = hyp(LT(x, suc(y)))
    g = OR(LT(x, y), EQ(x, y))

    def inject(q, other):
        return Fact(g, q.ctx, line('or', line('w', q.n, other), LT(x, y), EQ(x, y)))
    split_last = tri(x, y, lambda t: inject(t, EQ(x, y)), lambda t: inject(t, LT(x, y)),
        lambda t: absurd(p, gap(y, x, t), g))
    last = gens([x, y], intro(p.f, split_last))
    return [pred, last, gen(x, next_gt(x)), gen(x, znext(x))]
