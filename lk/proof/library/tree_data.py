"""Formulas shared by the tree, row, and pointwise stages. All values are natural numbers."""
from meanbase import *


def mask_at(i, d):
    return tagged(4, [i], d)


def entry(k, y, a):
    return tagged(23, [k, y], a)


def rules(n, u, c, e, root, loc=mask_at, f=entry):
    k, y, d, z, *_, p, q, a, b = vv(3622, 16)
    cap = suc(c)
    return [Ball(k, suc(n), Ball(y, u, Bex(a, cap, f(k, y, a)))),
            every([(k, suc(n)), (y, u), (a, cap), (b, cap)], [f(k, y, a), f(k, y, b)], EQ(a, b)),
            every([(k, n), (d, u), (y, u), (z, u), (p, cap), (a, cap), (b, cap)],
                  [loc(k, d), change(u, d, y, z), f(suc(k), y, p), f(k, y, a), f(k, z, b)], pairlaw(p, a, b, e)),
            every([(y, u), (a, cap)], [f(n, y, a)], EQ(a, root))]


def across(u, k, y, z, loc=mask_at):
    d = V(3648)
    return Bex(d, u, AND(loc(k, d), change(u, d, y, z)))


def components(u, y, loc=mask_at, f=entry):
    i, t, h, z = V(2450), V(3640), V(3647), V(3649)

    def sign(k, y, a):
        keep = AND(bit(i, y), -Bex(t, k, loc(t, i)))
        clean = Ball(i, u, IF(dy(i), iff(bit(i, h), keep)))
        return Bex(h, u, AND(clean, f(k, h, a)))

    def opposite(k, a):
        return Bex(z, u, AND(across(u, k, y, z, loc), sign(k, z, a)))
    return lambda k, p, q: AND(sign(k, y, p), opposite(k, q))


def channel_of(f, b):
    return lambda k, v: parts(f(k, v, v), 2)[b]


def sizes(x, c, values):
    return [*ran(values[:4], suc(mul(x, c))), *ran(values[4:8], suc(mul(x, cell(c)))), *ran(values[8:], suc(c))]


def readings(x, c, f, vs, frm=None):
    lanes = [scan(x, c, column(channel_of(f, b), i), x, vs[2 * i + b], frm=frm) for i in range(2) for b in range(2)]
    squares = [scan(x, cell(c), diagonal(lambda j, p, q: f(index(j, i), p, q), c, b), x, vs[4 + 2 * i + b], frm=frm)
             for i in range(2) for b in range(2)]
    boundary = [f(num(i), vs[8 + 2 * i], vs[9 + 2 * i]) for i in range(4)]
    return [*lanes, *squares, *boundary]


def grouped(vs, b):
    return total([*vs[8 + b::2], *vs[b:4:2]])


def residual(vs, positive, negative, eps):
    r, s = add(grouped(vs, 0), negative), add(grouped(vs, 1), positive)
    return [LE(r, add(eps, s)), LE(s, add(eps, r))]


def cube_hs(x, u, c, e, root, loc=mask_at, f=entry):
    n = row(x)
    return [dy(u), *layout(u, n, loc), *rules(n, u, c, e, root, loc, f), *guards(n, c), guards(x, cell(c))[6]]


def affine(A, B, v):
    return add(mul(A, v), B)


def linear(f, c, A, B):
    t = V(2433)
    return lambda k, y, v: Bex(t, suc(c), AND(f(k, y, t), EQ(v, affine(A, B, t))))


def coefficients(scale, old, new, side):
    a, b = (old, new) if side else (new, old)
    four = mul(num(4), scale)
    return mul(four, a), mul(mul(four, b), new)


def cross_bounds(c, e, scale):
    return mul(mul(num(8), scale), mul(c, c)), mul(mul(num(4), scale), mul(c, e))


def cross_term(scale, old, new, v, a, b):
    # a-b = scale * (2new-2old) * (2v-2new)
    p, q, r = map(twice, [new, old, v])
    pos = mul(scale, add(mul(p, r), mul(q, p)))
    neg = mul(scale, add(mul(p, p), mul(q, r)))
    return EQ(add(a, neg), add(b, pos))
