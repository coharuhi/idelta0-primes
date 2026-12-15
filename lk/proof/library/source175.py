"""Arithmetic parameters of the mixed-radix placement in S175."""
from locations import *


def phys(h, b, u, r):
    for _ in range(20):
        b, u, r = mul(b, b), mul(u, u), add(mul(b, r), r)
    return [h, b, u, r]


def rank_frame(h, b, u, r):
    v = V(282)
    return [LT(h, r), EQ(b, suc(r)), dy(b), Bex(v, suc(u), frame_rank(b, r, h, v))]


def address0(b, r, i, t):
    v = V(283)
    return AND(frame_rank(b, r, i, t), Ball(v, t, -frame_rank(b, r, i, v)))


def pick(frame0, w, i, v):
    _, b, u, r = frame0
    x, t = vv(44, 2)
    loc = add(mul(b, x), v)
    return Bex(t, suc(u), AND(address0(b, r, i, t), Bex(x, suc(w),
              AND(LE(mul(t, loc), w), LT(w, mul(t, suc(loc)))))))


def placement(frame0, layout0):
    base = phys(*frame0)
    H, rad, u, pred, small, ell, h = layout0

    def slot(i, v):
        p, j, t, r = vv(2610, 4)
        return nested([(p, H), (j, ell), (t, suc(u)), (r, h)], conj(EQ(i, add(mul(ell, p), j)),
                  address0(rad, pred, p, t), pick(base, small, j, r), EQ(v, mul(t, r))))
    return slot


def mixed_frame(frame0, layout0):
    base = phys(*frame0)
    H, rad, u, pred, small, ell, h = layout0
    x, y, k = vv(2155, 3)
    B, U = base[1:3]
    digit = lambda j, x: pick(base, small, j, x)
    trace = conj(digit(W.Z, W.O), Ball(k, ell, nested([(x, B), (y, B)], conj(
         digit(k, x), digit(suc(k), y), EQ(y, twice(x))))), digit(ell, h))
    return [*rank_frame(H, rad, u, pred), dy(u), LE(ell, base[0]), LT(small, mul(B, U)),
              LT(h, B), trace, LT(W.Z, ell), LE(h, rad)]


def mixed_guards(frame0, layout0, n):
    H, rad, u, pred, small, ell, h = layout0
    return [*rank_frame(*frame0), *mixed_frame(frame0, layout0), LE(n, mul(ell, H))]


def six(x):
    return add(twice(x), twice(twice(x)))


def doubled(x, k):
    for _ in range(k):
        x = twice(x)
    return x


def precision(x, J):
    D0 = rep(x, 8)
    E = add(D0, twice(mul(six(doubled(W.O, 20)), J)))
    return mul(D0, D0), add(D0, twice(mul(mul(six(J), J), E)))


def alphabet(t):
    room = W.O
    for _ in range(8):
        room = mul(t, room)
    return mul(twice(twice(W.O)), room)


def original_frame():
    return frame(), [V(2712), alphabet(V(1800)), V(2713), V(3), V(2715), V(2714), V(1800)]


def distinguish(f, g):
    if f == g:
        return
    while f * g > 0 and W.expr[abs(f)][0] == W.expr[abs(g)][0] and W.expr[abs(f)][0] != 'v':
        a, b = W.expr[abs(f)], W.expr[abs(g)]
        f, g = next((x, y) for x, y in zip(a[1:], b[1:]) if x != y)
    raise ValueError((show(f, 5), show(g, 5)))


def upper_scale(x):
    return mul(rep(x, 7), rep(x, 6))


def floor175():
    return rep(doubled(W.O, 10), 3)


def extra():
    return rep(alphabet(doubled(W.O, 80)), 80)


def inputs175():
    a = add(V(2430), extra())
    t = V(1800)
    frame0 = vv(1200, 5)
    M, L, p = V(3852), V(401), V(1762)
    J, code = V(2413), V(2310)
    word, amount, sw, sa = vv(2182, 4)
    d = rep(twice(t), 8)
    slack = add(d, twice(mul(six(doubled(W.O, 20)), J)))
    return [a, t, *frame0, M, L, p, d, J, code, sw, sa, *original_frame()[1], mul(d, d), V(2731), slack, word, amount]


def open_source(src, fields):
    inst0 = at(src, *fields)
    pre, tail = body(inst0.f, [], 54)
    return pre[2:], tail
