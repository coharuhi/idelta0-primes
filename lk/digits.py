"""PA-minus order algebra, division with remainder and packed digits.
Every function below writes ordinary LK lines. Inequality a <= b is !(b < a).
"""
import write as W
from write import *
from arithmetic import pa, tri, lt_trans, contra, add_lt, basics, gap
import blocks as bl


def data(p):
    return W.expr[abs(p.f)][1:]


def LE(a, b):
    return -LT(b, a)


def lift(e, g):
    s, t = data(e)
    return rw(e, lambda v: EQ(g(s), g(v)), refl(g(s)))


def combine(*es):
    e = es[0]
    for f in es[1:]:
        e = trans(e, f)
    return e


def L(e, p):
    x, y = data(p)
    return rw(e, lambda v: LT(v, y), p)


def H(e, p):
    x, y = data(p)
    return rw(e, lambda v: LT(x, v), p)


def left(e, p):
    y, x = data(p)
    return rw(e, lambda v: LE(v, y), p)


def right(e, p):
    y, x = data(p)
    return rw(e, lambda v: LE(x, v), p)


def weak_lt(p):
    x, y = data(p)
    return cut(pa(15, x), contrapose(lt_trans(p, hyp(LT(y, x))), LT(y, x)))


def with_le(p, less, equal):
    y, x = data(p)
    l = less(hyp(LT(x, y)))
    m = equal(hyp(EQ(x, y)))
    n = absurd(p, hyp(LT(y, x)), l.f)
    return cases(pa(17, x, y), l, cases(hyp(OR(EQ(x, y), LT(y, x))), m, n))


def lt_le(p, q):
    return with_le(q, lambda s: lt_trans(p, s), lambda e: H(e, p))


def le_lt(p, q):
    return with_le(p, lambda s: lt_trans(s, q), lambda e: L(flip(e), q))


def le_le(p, q):
    x = data(p)[1]
    z = data(q)[0]
    return cut(p, contrapose(le_lt(q, hyp(LT(z, x))), LT(z, x)))


def anti(p, q):
    return with_le(p, lambda t: absurd(t, q, EQ(data(p)[1], data(p)[0])), lambda e: e)


def bounded_succ(p):
    return le_lt(p, at(gt, data(p)[0]))


def from_succ(x, y, p):
    return cases(use(at(last, x, y), p), weak_lt(hyp(LT(x, y))), right(hyp(EQ(x, y)), pa(15, x)))


def discard(x, y, p):
    return use(at(DISC, x, y), p)


def add_r(p, z):
    return with_le(p, lambda s: weak_lt(add_lt(s, z)),
        lambda e: right(lift(e, lambda a: add(a, z)), pa(15, add(data(e)[0], z))))


def add_l(z, p):
    x, y = data(p)
    return H(pa(3, y, z), L(pa(3, x, z), add_lt(p, z)))


def plus_l(z, p):
    y, x = data(p)
    return right(pa(3, y, z), left(pa(3, x, z), add_r(p, z)))


def in_sum(x, y):
    return left(pa(1, x), plus_l(x, pa(5, y)))


def mul_lt(p, pos):
    x, y = data(p)
    z = data(pos)[1]
    return use(pa(13, x, y, z), pair(p, pos))


def mul_l(pos, p):
    x, y = data(p)
    z = data(pos)[1]
    return H(pa(12, y, z), L(pa(12, x, z), mul_lt(p, pos)))


def times_r(p, pos):
    z = data(pos)[1]
    return with_le(p, lambda lt: weak_lt(mul_lt(lt, pos)),
        lambda e: right(lift(e, lambda a: mul(a, z)), pa(15, mul(data(e)[0], z))))


def times_l(pos, p):
    y, x = data(p)
    z = data(pos)[1]
    return right(pa(12, y, z), left(pa(12, x, z), times_r(p, pos)))


def factor(pos, x):
    y = data(pos)[1]
    if x == Z:
        return right(flip(pa(9, y)), pa(15, Z))
    # x <= y*x, including when x=0
    return tri(Z, x, lambda h: left(combine(pa(12, O, x), pa(10, x)), times_r(use(pa(7, y), pos), h)),
               lambda e: left(e, pa(5, mul(y, x))),
               lambda bad: absurd(bad, pa(5, x), LE(x, mul(y, x))))


def succmul(b, q):
    return trans(pa(14, b, q, O), lift(pa(10, b), lambda v: add(mul(b, q), v)))


def quotient(b, n):
    q, r = V(81), V(82)
    return Bex(q, suc(n), Bex(r, b, EQ(n, add(mul(b, q), r))))


def division():
    b, n, q, r = V(83), V(84), V(85), V(86)
    pos = hyp(LT(Z, b))
    eq0 = flip(trans(pa(1, mul(b, Z)), pa(9, b)))
    base = bl.intro_exists(quotient(b, Z), [(Z, at(gt, Z)), (Z, pos)], eq0)

    def advance(lq, lr, e):
        mq = mul(b, q)
        start = combine(lift(e, suc), pa(2, mq, r, O))

        def small(p):
            lo = lt_trans(lq, at(gt, suc(n)))
            return bl.intro_exists(quotient(b, suc(n)), [(q, lo), (suc(r), p)], start)

        def exact(t):
            e1 = combine(start, lift(flip(t), lambda x: add(mq, x)), flip(succmul(b, q)), flip(pa(1, mul(b, suc(q)))))
            return bl.intro_exists(quotient(b, suc(n)), [(suc(q), add_lt(lq, O)), (Z, pos)], e1)
        return with_le(discard(r, b, lr), small, lambda t: exact(flip(t)))
    I = quotient(b, n)
    step = get(hyp(I), q, lambda lq, u: get(u, r, lambda lr, e: advance(lq, lr, e)))
    return gen(b, intro(pos.f, induction(n, I, base, step)))


def under(b, n, pos, q, r, lr, e):
    # n=b*q+r, r<b implies b*q <= n < b*(q+1).
    lo = right(flip(e), in_sum(mul(b, q), r))
    hi = H(flip(succmul(b, q)), L(flip(e), add_l(mul(b, q), lr)))
    return lo, hi


def compare(pos, x, y, lo1, hi1, lo2, hi2):
    # Equal floors by disjoint consecutive intervals.
    u = data(pos)[1]

    def bad(a, b, lt, lo, hi):
        ge = times_l(pos, discard(a, b, lt))
        false = lt_le(hi, le_le(ge, lo))
        return absurd(false, pa(15, data(false)[0]), EQ(x, y))
    return tri(x, y, lambda lt: bad(x, y, lt, lo2, hi1), lambda e: e, lambda lt: bad(y, x, lt, lo1, hi2))


def make_digit(n, u, r, q, pu, l, h):
    B = bl.B
    # q <= B*q <= B*q+r <= u*(B*q+r) <= n
    ge = le_le(factor(pb, q), le_le(in_sum(mul(B, q), r), le_le(factor(pu, add(mul(B, q), r)), l)))
    return give(bl.slot(n, u, r), q, bounded_succ(ge), pair(l, h))


def from_rem(n, u, r, pu, lt, e):
    # n=u*r+rem with rem<u, so the digit at u is r when r<B.
    rem = W.expr[data(e)[1]][2]
    lo, hi = under(u, n, pu, r, rem, lt, e)
    zero_sum = flip(trans(lift(pa(9, bl.B), lambda t: add(t, r)), trans(pa(3, Z, r), pa(1, r))))
    return make_digit(n, u, r, Z, pu, left(lift(zero_sum, lambda v: mul(u, v)), lo), H(lift(zero_sum, lambda v: mul(u, suc(v))), hi))


def digit_exists():
    u, n, t, r, q, s = [V(i) for i in range(90, 96)]
    B = bl.B
    pu = hyp(LT(Z, u))

    def decompose(lt, eqn):
        lo, hi = under(u, n, pu, t, r, lt, eqn)

        def smaller(ls, eqt):
            p = left(lift(eqt, lambda v: mul(u, v)), lo)
            b = H(lift(eqt, lambda v: mul(u, suc(v))), hi)
            return give(Bex(bl.x, B, bl.slot(n, u, bl.x)), s, ls, make_digit(n, u, s, q, pu, p, b))
        return get(at(use(at(div, B), pb), t), q, lambda _, f: get(f, s, smaller))
    pr = get(at(use(at(div, u), pu), n), t, lambda _, f: get(f, r, decompose))
    return gens([u, n], intro(pu.f, pr))


def digit_unique():
    B = bl.B
    u, n, x, y, q, t = [V(i) for i in range(96, 102)]
    pu, lx, ly, rx, ry = map(hyp, [LT(Z, u), LT(x, B), LT(y, B), bl.slot(n, u, x), bl.slot(n, u, y)])

    def finish(p, r):
        a, b = add(mul(B, q), x), add(mul(B, t), y)
        same = compare(pu, a, b, *split(p), *split(r))
        lo1, hi1 = under(B, a, pb, q, x, lx, refl(a))
        lo2, hi2 = under(B, b, pb, t, y, ly, refl(b))
        quot = compare(pb, q, t, lo1, hi1, right(flip(same), lo2), L(flip(same), hi2))
        e = trans(same, lift(flip(quot), lambda v: add(mul(B, v), y)))

        def fail(lt, eq0):
            eqc = L(eq0, add_l(mul(B, q), lt))
            return absurd(eqc, pa(15, data(eqc)[0]), EQ(x, y))
        return tri(x, y, lambda l: fail(l, e), lambda m: m, lambda g: fail(g, flip(e)))
    ans = get(rx, q, lambda _, p: get(ry, t, lambda _, r: finish(p, r)))
    return gens([u, n, x, y], intros([pu.f, lx.f, ly.f, rx.f, ry.f], ans))


def setup():
    global Z, O, pred, last, gt, zgt, DISC, div, pb, de, du
    Z, O = W.Z, W.O
    pred, last, gt, zgt = basics()
    x, y = V(78), V(79)
    lt = LT(x, y)
    DISC = gens([x, y], intro(lt, gap(x, y, hyp(lt))))
    div = division()
    pb = hyp(LT(Z, bl.B))
    de = digit_exists()
    du = digit_unique()
