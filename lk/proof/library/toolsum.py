"""Small algebraic proof steps used with prefix sums."""
from sums import *
import sums as S


def sum_rule(axes, i, s, f):
    return integrate(prove(axes + [i], f[0], f[1]), i, s)


def power(x):
    return mul(x, x)


def pos_product(l, r):
    return L(pa(9, D.data(l)[1]), D.mul_l(l, r))


def square_le(le):
    v, u = D.data(le)
    return le_le(P.scale(u, le), left(pa(12, v, u), P.scale(v, le)))


def replace_left(p, e):
    return left(e, p)


def beq(p, x, y):
    return as_eq(p, x, y)


def narrow(p, x, y):
    return P.adjust(p, x, y)


def combine_bounds(p, q):
    b, a = D.data(p)
    d, c = D.data(q)
    return le_le(p, left(P.identity_eq(c, b), q))


def advance_bound(p, q):
    a, b = D.data(p)
    v, u = D.data(q)
    return left(flip(as_eq(p, a, u)), q)


def triangle(p, q):
    # From a+b<=c infer a^2+2bc<=c^2+b^2 by writing c=b+w.
    # This helper is not required when q is a bare square estimate.
    return plus_bounds(p, q)


def separated(a, b, c, sep):
    # a+b<=c implies a²+2bc<=b²+c².
    wanted = add(power(a), twice(mul(b, c)))
    target = add(power(b), power(c))

    def seen(_, eqn):
        gap = W.expr[D.data(eqn)[0]][2]
        z = add(a, gap)
        eq = combine(flip(eqn), lift(pa(3, a, b), lambda t: add(t, gap)), pa(2, b, a, gap))
        rhs = add(power(b), power(add(b, z)))
        lhs = add(power(a), twice(mul(b, add(b, z))))
        out = P.adjust(plus_bounds(square_le(D.in_sum(a, gap)), pa(15, twice(mul(b, add(b, z))))), lhs, rhs)
        return rw(flip(eq), lambda t: LE(add(power(a), twice(mul(b, t))), add(power(b), power(t))), out)
    return with_le(sep, lambda lt: get(use(fact(IF(LT(add(a, b), c), Bex(V(1187), suc(c),
        EQ(add(add(a, b), V(1187)), c))), line('pa', 4, add(a, b), c, V(1187))), lt), V(1187), seen),
        lambda eq: seen(None, trans(pa(1, add(a, b)), eq)))


def both_le(a, b):
    return D.anti(a, b)


def small_count(N, M, V, pn, pv, proof):
    # n² V² k <= n V² W, cancel one n and V².
    k, w = M
    common = mul(N, power(V))
    out = P.adjust(proof, mul(common, mul(N, k)), mul(common, w))
    return cancel_times(pos_product(pn, pos_product(pv, pv)), out)


def zero_eq(a, b):
    return P.identity_eq(a, b)


def twofold(t):
    return t + t


def multiply_prefix(axes, i, out, values):
    # A sum whose every increment is zero also vanishes.
    return integrate(prove(axes + [i], eq(out.weight, S.Z), values), i, [out])


def bind_axis(e, k, t, lt):
    e.bound(k, t, lt)


def read_at(e, p, k, t):
    return p.use(e, {k: t})
