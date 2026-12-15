"""Enumerate the two offsets and two source lanes at every interior position."""
from linearorder import *
from product import Parts
from actual import prod_bound


def init(path):
    start(path)
    global count, h, n, u, one, two, zero, i, j, x, y, a, b, r, l, p, t, s, d, w, labels, left0, right0
    count, u, x, y = vv(3780, 4)
    one, two, zero = W.O, twice(W.O), W.Z
    h = add(count, two)
    n = twice(twice(count))
    left0 = i, p, r, t, l = vv(3784, 5)
    right0 = j, b, s, d, a = vv(3789, 5)


def binary(t, v):
    return add(twice(t), v)


def number(i, p, r):
    return binary(binary(i, p), r)


def label(x, i, p, r, t, l):
    return conj(EQ(x, number(i, p, r)), EQ(add(p, t), one), EQ(add(r, l), one))


def bounds(w):
    return [(w[0], count), *[(v, two) for v in w[1:]]]


def entire(x, vs):
    g = label(x, *vs)
    for v, b in reversed(bounds(vs)):
        g = Bex(v, b, g)
    return g


def complement(v, lt, t, callback):
    def at0(b, lb, eq):
        return callback(b, lb, eq)
    good = hyp(LT(v, one))
    eq0 = D.anti(D.from_succ(v, zero, H(flip(Y.zero_l(one)), good)), pa(5, v))
    lo = at0(one, at(D.gt, one), trans(lift(eq0, lambda z: add(z, one)), Y.zero_l(one)))
    hi = at0(zero, twice_pos(pa(6)), trans(pa(1, v), hyp(EQ(v, one))))
    return cases(use(at(D.last, v, one), lt), lo, hi)


def digit(value, size, lv, high, low, fn):
    positive = twice_pos(pa(6))

    def take(_, ll, eq):
        lo = D.under(two, value, positive, high, low, ll, eq)[0]
        upper = H(P.identity_eq(twice(size), mul(two, size)), lv)
        lh = prove_by_contra(LE(size, high), le_lt(lo, upper), D.times_l(positive, hyp(LE(size, high))))
        return fn(lh, ll, trans(eq, P.identity_eq(add(mul(two, high), low), binary(high, low))))
    return wrap_ex(at(use(at(D.div, two), positive), value), [high, low], take)


def parts(x, high, low, lt, eq):
    end = trans(eq, P.identity_eq(binary(high, low), add(mul(two, high), low)))
    return Parts(x, two, twice_pos(pa(6)), (low, high), (lt, lt), end)


def prove():
    h0 = V(3795)
    lx = hyp(LT(x, n))

    def choose(lh, lr, f):
        def step(li, lp, g):
            eq = trans(f, lift(g, lambda z: binary(z, r)))

            def first(u, lu, eq1):
                def second(v, lv, eq2):
                    return intro_exists(entire(x, left0), [(i, li), (p, lp), (r, lr), (u, lu), (v, lv)], pack(eq, eq1, eq2))
                return complement(r, lr, l, second)
            return complement(p, lp, t, first)
        return digit(h0, count, lh, i, p, step)
    existence = intro_all([(x, n)], digit(x, twice(count), lx, h0, r, choose))
    fields = map(hyp, [label(x, *left0), label(x, *right0)])
    f0, f1 = fields
    e0, c0, d0 = split(f0, 3)
    e1, c1, d1 = split(f1, 3)

    def lt(t):
        return hyp(LT(t, two))
    er, eq = parts(x, binary(i, p), r, lt(r), e0).same(parts(x, binary(j, b), s, lt(s), e1))
    ep, ei = parts(binary(i, p), i, p, lt(p), refl(binary(i, p))).same(parts(binary(i, p), j, b, lt(b), eq))
    et = cancel_left(combine(c0, flip(c1), lift(flip(ep), lambda v: add(v, d))), t, d)
    el = cancel_left(combine(d0, flip(d1), lift(flip(er), lambda v: add(v, a))), l, a)
    unique = intro_all([(x, n), *bounds(left0), *bounds(right0)], intros([f0.f, f1.f], pack(ei, ep, er, et, el)))
    f2 = hyp(label(y, *right0))
    same0 = hyp(EQ(binary(add(i, p), r), binary(add(j, b), s)))
    same1 = hyp(EQ(add(add(i, p), suc(t)), add(add(j, b), suc(d))))

    def base(i, p, t, q0):
        temp = P.identity_eq(add(add(i, p), suc(t)), add(i, suc(add(p, t))))
        return trans(temp, lift(q0, lambda z: add(i, suc(z))))
    left, right = base(i, p, t, c0), base(j, b, d, split(f2, 3)[1])
    indices = cancel_left(combine(pa(3, two, i), flip(left), same1, right, pa(3, j, two)), i, j)

    def reduce(i, p, r):
        return P.identity_eq(number(i, p, r), add(twice(i), binary(add(i, p), r)))
    ident = combine(e0, reduce(i, p, r), P.both(lift(indices, twice), same0, add), flip(reduce(j, b, s)), flip(proj(f2, 0)))
    distinct = intro_all([(x, n), (y, n), *bounds(left0), *bounds(right0)], intros([f0.f, f2.f, same0.f, same1.f], ident))
    return gen(count, pack(existence, unique, distinct))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())
