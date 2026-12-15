"""Generate ordinary first-order proofs about powers with no exponent variable."""
from common import *
import tile as T


def init(path):
    global Z, O, two, a, c, k, l, z, q, f, b, n
    T.init(path)
    Z, O, b, n = T.Z, T.O, T.b, T.n
    two = twice(O)
    a, c, k, l, z, q, f = map(V, range(240, 247))


def even(x):
    return Bex(k, suc(x), EQ(twice(k), x))


def dy(x):
    return AND(LT(Z, x), Ball(a, suc(x), Ball(c, suc(x),
            chain(EQ(mul(a, c), x), LT(O, a), even(a)))))


def mark(x):
    return AND(dy(x), Bex(l, suc(x), EQ(add(x, l), add(O, mul(q, l)))))


def zero_l(x):
    return combine(pa(3, Z, x), pa(1, x))


def one_l(x):
    return combine(pa(12, O, x), pa(10, x))


def prod2(x):
    return combine(distribute_right(O, O, x), lift(one_l(x), lambda y: twice(y)))


def by2(x):
    return combine(pa(14, x, O, O), lift(pa(10, x), lambda y: twice(y)))


def eq_twice(e):
    _, u, _ = W.expr[D.data(e)[0]]
    _, v, _ = W.expr[D.data(e)[1]]

    def bad(lt, proof):
        return reject(L(proof, twice_lt(lt)), EQ(u, v))
    return tri(u, v, lambda t: bad(t, e), lambda t: t, lambda t: bad(t, flip(e)))


def halve_le(le):
    d2, x2 = D.data(le)
    d, x = W.expr[d2][1], W.expr[x2][1]
    bad = hyp(LT(d, x))
    return prove_by_contra(bad.f, twice_lt(bad), le)


def factor_bounds(pos, e):
    # Positive x=uv gives u,v <= x even if positivity of factors is not supplied.
    prod, x = D.data(e)
    _, u, v = W.expr[prod]

    def zero(eq):
        cut0 = combine(flip(e), lift(flip(eq), lambda t: mul(u, t)), pa(9, u))
        return reject(H(cut0, pos), LE(u, x))

    def positive(p):
        return right(e, right(pa(12, v, u), D.factor(p, u)))
    return caseZero(v, zero, positive), right(e, D.factor(pos_left(pos, e), v))


def pos_left(pos, e):
    prod, x = D.data(e)
    _, u, v = W.expr[prod]
    eq = hyp(EQ(Z, u))
    t = combine(flip(e), lift(flip(eq), lambda t: mul(t, v)), pa(12, Z, v), pa(9, v))
    return caseZero(u, lambda _: reject(H(t, pos), LT(Z, u)), lambda p: p)


def is_even(pw, large):
    pos, prop = split(pw)
    x = D.data(pos)[1]
    return apply(inst(inst(prop, x, at(D.gt, x)), O, lt_trans(large, at(D.gt, x))), pa(10, x), large)


def dy_one():
    bad = le_lt(D.from_succ(a, O, hyp(LT(a, suc(O)))), hyp(LT(O, a)))
    return pair(pa(6), gens_bounded(O, reject(bad, even(a))))


def gens_bounded(x, result):
    return intro_all([(a, suc(x)), (c, suc(x))], intros([EQ(mul(a, c), x), LT(O, a)], result))


def gap_le(x, y, w, bound, fn):
    # Carry the additive difference through a finite case split.
    d = IF(LT(x, y), Bex(w, suc(y), EQ(add(x, w), y)))

    def diff(h):
        return get(use(fact(d, line('pa', 4, x, y, w)), h), w, lambda _, eq: fn(w, eq))
    return with_le(bound, diff, lambda eq: fn(Z, trans(pa(1, x), eq)))


def dy_double():
    # An odd divisor a=(2t+1) of 2x gives 2(tc)+c=2x. Take s=x-tc,
    # cancel 2tc and then 2. Thus c=2s and as=x.
    x, t, r, w = map(V, range(250, 254))
    pw = hyp(dy(x))
    pos, prop = split(pw)
    e = hyp(EQ(mul(a, c), twice(x)))
    big = hyp(LT(O, a))

    def quotient(lt, lr, rem):
        main = combine(rem, lift(prod2(t), lambda i: add(i, r)))

        def if_even(eq):
            half = combine(main, lift(eq, lambda i: add(twice(t), i)), pa(1, twice(t)))
            return give(even(a), t, lt, flip(half))

        def if_odd(eq):
            val = trans(main, lift(eq, lambda i: add(twice(t), i)))
            tc = mul(t, c)
            calc = combine(lift(flip(one_l(c)), lambda i: add(twice(tc), i)),
                         lift(flip(distribute_right(t, t, c)), lambda i: add(i, mul(O, c))),
                         flip(distribute_right(twice(t), O, c)), lift(flip(val), lambda i: mul(i, c)), e)
            small = halve_le(right(calc, D.in_sum(twice(tc), c)))

            def diff(s, g):
                decomp = trans(flip(four(tc, s, tc, s)), lift(g, twice))
                half_c = cancel_left(trans(calc, flip(decomp)), c, twice(s))
                prod = combine(flip(pa(14, a, s, s)), lift(flip(half_c), lambda i: mul(a, i)), e)
                divides = eq_twice(prod)
                la, ls = factor_bounds(pos, divides)
                return apply(inst(inst(prop, a, D.bounded_succ(la)), s, D.bounded_succ(ls)), divides, big)
            return gap_le(tc, x, w, small, diff)
        # 0 <= r < 2 gives the two possible remainders.
        return cases(use(at(D.last, r, O), lr),
            if_even(D.anti(hyp_le_zero(r, hyp(LT(r, O))), pa(5, r))), if_odd(hyp(EQ(r, O))))
    out = wrap_ex(at(use(at(D.div, two), twice_pos(pa(6))), a), [t, r], quotient)
    return gen(x, intro(pw.f, pair(twice_pos(pos), gens_bounded(twice(x), out))))


def hyp_le_zero(r, lt):
    return caseZero(r, lambda eq: same_le(flip(eq)), lambda p: absurd(lt, use(pa(7, r), p), LE(r, Z)))


def dy_half():
    # A divisor of x also divides 2x.
    x = V(255)
    pw = hyp(dy(twice(x)))
    pos, prop = split(pw)
    eq = hyp(EQ(Z, x))
    val = lift(eq, twice)
    px = caseZero(x, lambda _: reject(H(combine(flip(val), pa(1, Z)), pos), LT(Z, x)), lambda p: p)
    la = lt_le(hyp(LT(a, suc(x))), D.add_r(D.in_sum(x, x), O))
    lc = D.bounded_succ(plus_bounds(*[D.from_succ(c, x, hyp(LT(c, suc(x))))] * 2))
    e = hyp(EQ(mul(a, c), x))
    lifted = trans(pa(14, a, c, c), lift(e, twice))
    result = apply(inst(inst(prop, a, la), twice(c), lc), lifted, hyp(LT(O, a)))
    return gen(x, intro(pw.f, pair(px, gens_bounded(x, result))))
