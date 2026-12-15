"""Invert a certificate at level two and at a specified square level."""
from decode import *
import decode as D0
cost = A0.octuple
up = A0.up


def init_inv(path, src='decode'):
    global h, B, U, m, K, C, Z, O, two, cap, full, wide, expand0, seed0, builders, how, ew
    D0.load_all(path, src)
    h, B, U, m, K, C, Z, O, two, cap = R0.h, R0.B, R0.U, R0.m, R0.K, R0.C, R0.Z, R0.O, R0.two, R0.cap
    full = D0.full
    wide = D0.wide
    if src == 'decode':
        expand0, seed0, a, b, c, d = split(full, 6)
        builders = {'+': a, '*': b}
        how = {'+': c, '*': d}
        ew = dictionary(seed0)


def dictionary(p):
    return dict(zip(basewords(), split(p, 8)))


def exactcell(s, k, x, y, out):
    z = V(736)
    g = op(s, k, x, y, z)
    return Ball(z, s, AND(IF(g, EQ(z, out)), IF(EQ(z, out), g)))


def table0():
    return conj(*(exactcell(two, *a) for a in basewords()))


def slim(s, b, k):
    x, y, z = vv(1450, 3)
    return F.guards(s, [x, y, z], IF(op(s, k, x, y, z), certified(code(s, k, x, y, z), b)))


def tight(s, b):
    return AND(slim(s, b, '+'), slim(s, b, '*'))


def single(s, k):
    x, y, z, v = vv(1580, 4)
    return F.guards(s, [x, y, z, v], chain(op(s, k, x, y, z), op(s, k, x, y, v), EQ(z, v)))


def functional(s):
    return AND(single(s, '+'), single(s, '*'))


def tightup(s, a, b, le, p, expand):
    x, y, z = vv(1450, 3)

    def one(k, rule):
        l = [(t, s) for t in (x, y, z)]
        graph_ = op(s, k, x, y, z)
        val = use(many(rule, *[guard(t, s) for t in (x, y, z)]), hyp(graph_))
        return close(l, [graph_], apply(at(expand, code(s, k, x, y, z), a, b), le, val))
    return pair(*(one(k, pr) for k, pr in zip('+*', split(p))))


def cmp_sq(r, q, e, pr, pq):
    def less(a, b, lt, pa, pb, eq):
        small = lt_trans(D.mul_l(pa, lt), D.mul_lt(lt, pb))
        return reject(L(eq, small), EQ(r, q))
    return tri(r, q, lambda p: less(r, q, p, pr, pq, e), lambda p: p,
               lambda p: less(q, r, p, pq, pr, flip(e)))


def no_rise(proof, k, goal):
    r, c = vv(1460, 2)
    vs = vars_(k, 1462)

    def got(*args):
        big, same, _ = split(args[-1], 3)
        return reject(H(flip(same), sq_big(r, big)[1]), goal)
    return wrap_ex(proof, [r, c] + vs, got)


def ground():
    x, y, z = vv(1450, 3)
    small = {Z: lt_trans(pa(6), at(D.gt, O)), O: at(D.gt, O)}

    def cell(vals):
        k, a, b, d = vals
        v = V(736)
        g = hyp(op(two, k, a, b, v))
        dec = use(many(how[k], (two, wide[two]), (a, small[a]), (b, small[b]), guard(v, two)), g)
        out = EQ(v, d)

        def accept(j, bits):
            p, q, r = split(bits, 3)
            for e in p, q:
                if first(e) != last(e):
                    return tag_bad(e, out)
            assert r.f == out
            return r
        first_ = either(dec, lambda i, part: either(proj(part, 1), accept, n=4) if not i else no_rise(part, k, out))
        act = apply(at(expand0, code(two, k, a, b, d), O, h), use(pa(7, h), R0.top), ew[vals])
        back = rw(flip(hyp(out)), lambda t: op(two, k, a, b, t), act)
        return intro_all([(v, two)], pair(intro(g.f, first_), intro(out, back)))

    def shrink(k):
        old = op(two, k, x, y, z)
        dec = use(many(how[k], (two, wide[two]), *map(lambda a: guard(a, two), [x, y, z])), hyp(old))
        target = certified(code(two, k, x, y, z), O)

        def accept(j, bits):
            f, g, l = split(bits, 3)
            _, a, b, c = [r for r in basewords() if r[0] == k][j]
            e = ew[k, a, b, c]
            e = rw(flip(f), lambda t: certified(code(two, k, t, b, c), O), e)
            e = rw(flip(g), lambda t: certified(code(two, k, x, t, c), O), e)
            return rw(flip(l), lambda t: certified(code(two, k, x, y, t), O), e)
        pr = either(dec, lambda i, part: either(proj(part, 1), accept, n=4) if not i else no_rise(part, k, target))
        return close([(t, two) for t in [x, y, z]], [old], pr)
    return pair(pack(*map(cell, basewords())), pair(shrink('+'), shrink('*')))


def exposed(r, c, k, x, y, z):
    vs = vars_(k, 1470)
    out, deps = extend(r, c, k, vs)
    return bounded(r, vs, conj(EQ(x, out[2]), EQ(y, out[3]), EQ(z, out[4]), *(op(*d) for d in deps)))


def invert(k):
    q, d, x, y, z = vv(1485, 5)
    big, lt, half = map(hyp, [LT(O, q), LT(sq(q), C), EQ(twice(d), q)])
    inp = [(x, sq(q)), (y, sq(q)), (z, sq(q))]
    g = hyp(op(sq(q), k, x, y, z))
    rev = use(many(how[k], (sq(q), lt), *[guard(*a) for a in inp]), g)
    target = exposed(q, d, k, x, y, z)

    def not_two(p):
        return reject(H(proj(p, 0), sq_big(q, big)[1]), target)
    r, c = V(1490), V(1491)

    def got(*args):
        _, _, *ls, body = args
        b, same, old, info = split(body, 4)
        qr = cmp_sq(q, r, same, lt_trans(pa(6), big), lt_trans(pa(6), b))
        dc = doubled_eq(d, c, combine(half, qr, flip(old)))
        ans = intro_exists(exposed(r, c, k, x, y, z), list(zip(vs, ls)), info)
        ans = rw(flip(qr), lambda t: exposed(t, c, k, x, y, z), ans)
        return rw(flip(dc), lambda t: exposed(q, t, k, x, y, z), ans)
    vs = vars_(k, 1492)
    end = either(rev, lambda i, part: not_two(part) if not i else wrap_ex(part, [r, c] + vs, got))
    return close([(q, C), (d, q)] + inp, [big.f, lt.f, half.f, g.f], end)


def prove():
    return finish_frame(pack(expand0, ground(), builders['+'], builders['*'], invert('+'), invert('*')))


if __name__ == '__main__':
    init_inv(sys.argv[1])
    W.finish(prove())
