"""One numbering of positions may use a proper subset of the dyadic masks."""
from word_data import *


def other(i, d):
    return tagged(9, [i], d)


def tagbit(i):
    return tagged(7, [i], W.Z)


def read(u, loc, y, i):
    d = V(2741)
    return Bex(d, u, conj(dy(d), loc(i, d), bit(d, y)))


def request(n, loc, test, t):
    i = V(2740)
    return Bex(i, n, AND(loc(i, t), test(i)))


def written(n, u, loc, test, z):
    t = V(2450)
    return Ball(t, u, IF(dy(t), iff(bit(t, z), request(n, loc, test, t))))


def encode(n, m, u, A, B, y, z):
    return written(n, u, B, lambda i: read(m, A, y, i), z)


def covers(n, m, loc):
    d, i = vv(748, 2)
    return every([(d, m)], [dy(d)], Bex(i, n, loc(i, d)))


def properties(n, u, loc, test):
    z, w, i, d = vv(750, 4)
    form = lambda z: written(n, u, loc, test, z)
    return [Bex(z, u, form(z)),
         every([(z, u), (w, u)], [form(z), form(w)], EQ(z, w)),
         every([(i, n), (d, u)], [loc(i, d)], dy(d)),
         W.A(z, every([(i, n), (d, u)], [loc(i, d)], iff(read(u, loc, z, i), bit(d, z)))),
         W.A(z, IF(form(z), Ball(i, n, iff(read(u, loc, z, i), test(i))))),
         W.A(z, IF(form(z), encode(n, u, u, loc, loc, z, z))),
         IF(covers(n, u, loc), W.A(z, encode(n, u, u, loc, loc, z, z)))]


def at_bit(p, d, ld, dd):
    return law(p, d, ld, dd)


def supply(n, u, loc, test, du, layout_facts):
    def plug(t, v):
        tag, args = locate(t)
        if tag == 4 and len(args) == 1:
            return loc(args[0], v)
        if tag == 7 and len(args) == 1 and v == W.Z:
            return test(args[0])
        return R(t, v)
    src = at(expand.copy('placement', plug), n, u)
    return split(apply(src, du, *layout_facts), 7)


def transport_hs(n, m, u, A=mask_at, B=other):
    return [dy(m), *layout(m, n, A), dy(u), *layout(u, n, B)]


def transport(n, m, u, A=mask_at, B=other):
    y, z, v, w, k, d, t = vv(762, 7)

    def enc(y, z):
        return encode(n, m, u, A, B, y, z)

    def canonical(z, w):
        return encode(n, u, u, B, B, z, w)
    return [W.A(y, Bex(z, u, enc(y, z))),
            W.A(y, every([(z, u), (w, u)], [enc(y, z), enc(y, w)], EQ(z, w))),
            W.A(y, every([(z, u)], [enc(y, z)], canonical(z, z))),
            every([(v, u), (z, u), (w, u)], [canonical(v, z), canonical(v, w)], EQ(z, w)),
            every([(k, n), (d, m), (t, u), (y, m), (v, m), (z, u), (w, u)],
                [A(k, d), B(k, t), change(m, d, y, v), enc(y, z), enc(v, w)], change(u, t, z, w)),
            IF(covers(n, m, A), every([(y, m), (z, u)], [enc(y, z)], encode(n, u, m, B, A, z, y))),
            W.A(z, Bex(y, m, encode(n, u, m, B, A, z, y))),
            W.A(z, every([(y, m), (v, m)], [encode(n, u, m, B, A, z, y), encode(n, u, m, B, A, z, v)], EQ(y, v)))]


def event(z):
    return tagged(6, [z], W.Z)


def accept(n, u, B, F, z):
    a = V(2801)
    return Bex(a, u, AND(encode(n, u, u, B, B, z, a), F(a)))


def decoded(n, m, u, A, B, H, z):
    y = V(790)
    return Bex(y, m, AND(encode(n, u, m, B, A, z, y), H(y)))


def compatible(n, m, u, A, B, H, F):
    y, z = vv(788, 2)
    return every([(y, m), (z, u)], [encode(n, m, u, A, B, y, z)], iff(H(y), F(z)))


def branch(n, u, B, k, z, l, w):
    i = V(3330)
    return AND(EQ(l, z), Bex(i, u, AND(B(k, i), change(u, i, z, w))))


def initial(n, u, c, e, B, G, F):
    k, z, l, w, v, p, r = vv(3302, 7)
    a = V(3334)
    cap = suc(c)
    return conj(Ball(k, suc(n), Ball(z, u, Bex(v, cap, G(k, z, v)))),
        every([(k, n), (z, u), (l, u), (w, u), (v, cap), (p, cap), (r, cap)],
          [branch(n, u, B, k, z, l, w), G(suc(k), z, v), G(k, l, p), G(k, w, r)], pairlaw(v, p, r, e)),
        All([k, z, v, p], chain(G(k, z, v), G(k, z, p), EQ(v, p))),
        Ball(z, u, W.A(v, IF(G(W.Z, z, v), indicator(accept(n, u, B, F, z), v, c)))),
        Bex(a, cap, Ball(z, u, W.A(v, IF(G(n, z, v), EQ(v, a))))))


def smalltree(n, m, s, f, A, T, H):
    # Remove the list index of the word-family statement.
    raw = family(n, m, W.O, s, f, A, lambda _, k, y, v: T(k, y, v), lambda _, y: H(y))
    return W.expr[-W.expr[-raw][2]][2]


def floor_at(c, s, r, a):
    return AND(LE(mul(c, a), mul(s, r)), LT(mul(s, r), mul(c, suc(a))))


def pull(n, m, u, c, s, A, B, G):
    z, r = vv(791, 2)

    def T(k, y, a):
        return Bex(z, u, Bex(r, suc(c), conj(encode(n, m, u, A, B, y, z), G(k, z, r), floor_at(c, s, r, a))))
    return T
