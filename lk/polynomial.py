"""Write the associativity, commutativity and distributivity steps for
explicit polynomial identities. The checker has no arithmetic normalizer."""
from common import *


def init():
    for f in (normal, insert, merge, product):
        f.cache_clear()


def wrap(e, f):
    s, t = D.data(e)
    return refl(f(s)) if s == t else lift(e, f)


def link(*proofs):
    paths = [e for e in proofs if D.data(e)[0] != D.data(e)[1]]
    if not paths:
        return proofs[0]
    for e, f in zip(paths, paths[1:]):
        assert D.data(e)[1] == D.data(f)[0]
    return combine(*paths)


def both(e, f, op):
    x, y = D.data(e)
    s, t = D.data(f)
    return link(wrap(e, lambda v: op(v, s)), wrap(f, lambda v: op(y, v)))


def op_(tag):
    if tag == '+':
        return add, W.Z, 1, 2, 3
    return mul, W.O, 10, 11, 12


@cache
def insert(tag, x, y):
    # x is a single monomial (or variable), y already sorted.
    op, unit, last, assoc, comm = op_(tag)
    if x == unit:
        return trans(pa(comm, x, y), pa(last, y))
    if y == unit:
        return pa(last, x)
    if W.expr[y][0] != tag:
        return refl(op(x, y)) if x <= y else pa(comm, x, y)
    _, b, c = W.expr[y]
    if x <= b:
        return refl(op(x, y))
    return link(flip(pa(assoc, x, b, c)), wrap(pa(comm, x, b), lambda z: op(z, c)),
                pa(assoc, b, x, c), wrap(insert(tag, x, c), lambda z: op(b, z)))


@cache
def merge(tag, x, y):
    op, unit, last, assoc, comm = op_(tag)
    if y == unit:
        return pa(last, x)
    if W.expr[x][0] != tag:
        return insert(tag, x, y)
    _, a, b = W.expr[x]
    tail = merge(tag, b, y)
    return link(pa(assoc, a, b, y), wrap(tail, lambda z: op(a, z)), insert(tag, a, D.data(tail)[1]))


@cache
def product(x, y):
    if y == W.Z:
        return pa(9, x)
    if x == W.Z:
        return trans(pa(12, x, y), pa(9, y))
    if W.expr[y][0] == '+':
        _, a, b = W.expr[y]
        u, v = product(x, a), product(x, b)
        return link(pa(14, x, a, b), both(u, v, add), merge('+', D.data(u)[1], D.data(v)[1]))
    if W.expr[x][0] == '+':
        return link(pa(12, x, y), product(y, x))
    return merge('*', x, y)


@cache
def normal(t):
    op, *args = W.expr[t]
    if op not in ('+', '*'):
        return refl(t)
    x, y = map(normal, args)
    a, b = D.data(x)[1], D.data(y)[1]
    if op == '+':
        return link(both(x, y, add), merge('+', a, b))
    return link(both(x, y, mul), product(a, b))


def identity_eq(x, y):
    if x == y:
        return refl(x)
    a, b = normal(x), normal(y)
    assert D.data(a)[1] == D.data(b)[1], (show(x, 10), show(y, 10))
    return link(a, flip(b))


def adjust(p, x, y):
    b, a = D.data(p)
    if a != x:
        p = left(identity_eq(a, x), p)
    if b != y:
        p = right(identity_eq(b, y), p)
    return p


def scale(c, pr):
    b, a = D.data(pr)

    def zero(eq):
        def vanish(k):
            return combine(lift(flip(eq), lambda t: mul(t, k)), pa(12, W.Z, k), pa(9, k))
        return same_le(trans(vanish(a), flip(vanish(b))))
    return caseZero(c, zero, lambda pos: D.times_l(pos, pr))


def plus(*ps):
    p = ps[0]
    for q in ps[1:]:
        p = plus_bounds(p, q)
    return p


def cancel(p, x, y, c):
    # x+c <= y+c implies x<=y
    p = adjust(p, add(x, c), add(y, c))
    rev = hyp(LT(y, x))
    return prove_by_contra(rev.f, add_lt(rev, c), p)


def square(x):
    return mul(x, x)


def nonnegative(x, y):
    # 2xy <= x^2 + y^2, by expanding the square of the additive gap.
    def side(h):
        b, a = D.data(h)
        # Use the nonnegative square of the additive gap.
        def gap_(_, eq):
            z = V(1188)
            val = add(square(a), square(add(a, z)))
            le = adjust(D.in_sum(twice(mul(a, add(a, z))), square(z)),
                      twice(mul(a, add(a, z))), val)
            le = rw(eq, lambda v: LE(twice(mul(a, v)), add(square(a), square(v))), le)
            return adjust(le, twice(mul(x, y)), add(square(x), square(y)))
        return get(use(fact(IF(LT(a, b), Bex(V(1188), suc(b), EQ(add(a, V(1188)), b))),
                  line('pa', 4, a, b, V(1188))), hyp(LT(a, b))), V(1188), gap_)

    def same(e):
        return rw(e, lambda u: LE(twice(mul(x, u)), add(square(x), square(u))), pa(15, twice(square(x))))
    return tri(x, y, lambda h: side(weak_lt(h)), same, lambda h: side(weak_lt(h)))
