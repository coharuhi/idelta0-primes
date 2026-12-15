"""Finite expansion of one interpolation layer. No function symbol in LK."""
from plane import *
import plane as plane
import tabulate as tab
from functools import cache
import sys
sys.setrecursionlimit(100000)


def setup(path, count):
    global h, q, K, Z, O, cap, d, r, v, w, t, u, dim, degree, rights, dc, dq, room, side
    assert 1 <= count <= 32
    dim = count
    load_plane(path, 'determined')
    h, q, K, Z, O, cap = AP.h, AP.q, AP.K, W.Z, W.O, AP.cap
    r, d, v, w, t, u = vv(3810, 6)
    side = suc(d)
    degree = [Z]
    for _ in range(dim):
        degree.append(add(degree[-1], twice(d)))
    room = hyp(LT(degree[-1], cap))
    rights = [room]
    for n in reversed(range(dim)):
        rights.insert(0, le_lt(D.in_sum(degree[n], twice(d)), rights[0]))
    length = le_lt(right(pa(3, twice(d), Z), D.in_sum(twice(d), Z)), rights[1])
    dc = le_lt(D.in_sum(d, d), length)
    dq = qarg(d)[1]


def labels(n):
    return vv(3500 + 4 * (n - 1), 4)


def x(i):
    return V(3650 + i)


def axis(i):
    return [V(k + i) for k in (3690, 3730, 3770)]


def coord(i, t):
    y, a, b = axis(i)
    return curve(y, t, a, b)


def coords(n):
    return [(x(i), q) for i in range(1, n + 1)]


def gridbox(n):
    return [(x(i), side) for i in range(1, n + 1)]


def params(n):
    return [(a, q) for i in range(1, n + 1) for a in axis(i)]


def child(j, l):
    return add(mul(j, side), l)


def at_grid(n, j):
    for i in reversed(range(1, n + 1)):
        j = child(j, x(i))
    return j


def bit(j, v):
    return AND(IF(R(j, Z), EQ(v, O)), IF(-R(j, Z), EQ(v, Z)))


def checks(n):
    return lambda j, z: layer(n - 1, child(r, j), z)


def data(n, prefix, L):
    i, z, _, _ = labels(n)
    return Ball(i, side, Bex(z, q, AND(S.read(L, i, z), layer(n - 1, child(prefix, i), z))))


def body(n, prefix, out, L, P):
    return conj(data(n, prefix, L), fits(P, d, L, V(1989)), eqn(ev(P, d, x(n)), out))


@cache
def layer(n, prefix, out):
    if n == 0:
        return bit(prefix, out)
    _, _, L, P = labels(n)
    return Bex(L, K, Bex(P, K, body(n, prefix, out, L, P)))


def open_layer(s, pr):
    L, ll, rest = s.take(pr, K)
    P, lp, info = s.take(rest, K)
    tab_, fit, value = split(info, 3)
    return L, P, tab_, fit, value


def read_word(s, A, tab_, j, lj):
    val, lv, row = s.take(inst(tab_, j, lj), q)
    rd, prev = split(row)
    same = s.recognize(dig(A, j), val, lv, rd)
    return val, lv, prev, same


def base():
    pred = R(r, Z)

    def value(c, p, which):
        yes, no = hyp(pred), hyp(-pred)
        a = refl(c) if which else absurd(yes, no, EQ(c, O))
        b = absurd(yes, no, EQ(c, Z)) if which else refl(c)
        return give(Bex(v, q, bit(r, v)), c, p, pair(intro(pred, a), intro(-pred, b)))
    s = scope()
    total = gen(r, by_cases(pred, lambda a: value(O, s.bound(O, q), True), lambda b: value(Z, s.bound(Z, q), False)))
    a, b = hyp(bit(r, v)), hyp(bit(r, w))

    def same(i, p):
        return trans(use(proj(a, i), p), flip(use(proj(b, i), p)))
    eq = by_cases(pred, lambda p: same(0, p), lambda p: same(1, p))
    unique = gen(r, S.close([(v, q), (w, q)], eq, [a.f, b.f]))
    grid = gen(r, S.close([(v, q)], a, [a.f]))
    return total, unique, grid


def supply(n, raw):
    i, z, L, P = labels(n)
    first_ = at(raw, child(r, i))
    values = get(first_, w, lambda lw, yes: give(Bex(z, q, layer(n - 1, child(r, i), z)), w, lw, yes))
    supplied = S.close([(i, side)], values)
    table_ = tab.pack_choices(d, dc, checks(n), supplied, keys=(i, z))
    s = scope(dc)
    A, la, tab_ = s.take(table_, K)
    G, lg, fit = interpolate_on(s, A, d, dc, dq, V(1989))
    val = ev(G, d, x(n))
    out, lo = s.arg(val)
    value = s.write(val, out, refl(out))
    inside = Bex(P, K, body(n, r, out, A, P))
    section = give(layer(n, r, out), A, la, give(inside, G, lg, pack(tab_, fit, value)))
    result = give(Bex(v, q, layer(n, r, v)), out, lo, section)
    return gen(r, s.finish(result))


def unique(n, raw):
    s = scope(dc)
    inputs = [layer(n, r, z) for z in (v, w)]
    A, P, T, fit, src = open_layer(s, hyp(inputs[0]))
    B, Q, U, hit, dst = open_layer(s, hyp(inputs[1]))
    j = V(1989)
    l = through(j, d)
    f = s.branch(restrict(j, d, l, dq), restrict(j, d, l, dc))
    a, la, prev, ea = read_word(f, A, T, j, l)
    b, lb, other, eb = read_word(f, B, U, j, l)
    ident = apply(many(at(raw, child(r, j)), (a, la), (b, lb)), prev, other)
    left_ = f.read_eq(ev(P, d, j), dig(A, j), inst(fit, j, l))
    right_ = f.read_eq(ev(Q, d, j), dig(B, j), inst(hit, j, l))
    line_ = f.write(ev(P, d, j), ev(Q, d, j), combine(left_, ea, ident, flip(eb), flip(right_)))
    equal = S.close([(j, side)], f.finish(line_))
    lemma = use(inst(E0.pieces['determined'], d, dc), dq)
    all_ = use(many(lemma, s_arg(s, P, K), s_arg(s, Q, K)), equal)
    x0 = x(n)
    pr = combine(flip(s.read_eq(ev(P, d, x0), v, src)),
        point_read(s, x0, ev(P, d, x0), ev(Q, d, x0), all_), s.read_eq(ev(Q, d, x0), w, dst))
    return gen(r, S.close([(v, q), (w, q)], s.finish(pr), inputs))


def on_grid(n, raw):
    j = x(n)
    l = through(j, d)
    s = scope(dc, restrict(j, d, l, dq), restrict(j, d, l, dc))
    inp = layer(n, r, v)
    A, P, T, fit, src = open_layer(s, hyp(inp))
    a, la, prev, ea = read_word(s, A, T, j, l)
    equal = combine(flip(s.read_eq(ev(P, d, j), v, src)),
                  s.read_eq(ev(P, d, j), dig(A, j), inst(fit, j, l)), ea)
    bit_a = use(inst(at(raw, child(r, j)), a, la), prev)
    answer = rw(flip(equal), lambda z: bit(at_grid(n, r), z), bit_a)
    return gen(r, S.close([(v, q)], s.finish(answer), [inp]))


def close_cells(pr, n):
    total, single, grid = pr
    return pair(S.close(coords(n), pair(total, single)), S.close(gridbox(n), grid))


def compute(count):
    pr = base()
    for n in range(1, count + 1):
        pr = supply(n, pr[0]), unique(n, pr[1]), on_grid(n, pr[2])
        if n % 4 == 0:
            print('interpolation', n, W.proofs, len(W.expr), flush=True)
    return close_cells(pr, count)


def theorem(out):
    return S.theorem(gen(d, intros([dq.f, room.f], out)))


if __name__ == '__main__':
    setup(sys.argv[1], int(sys.argv[2]))
    W.finish(theorem(compute(dim)))
