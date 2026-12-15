"""Pay the simultaneous first-pass bounds using integer inequalities."""
from doublinglist import *
import doublinglist as A, span, reuse
from actual import prod_bound
up = span.up


def rep(x, k):
    for _ in range(k):
        x = twice(x)
    return x


def powerbound(pr, k):
    for _ in range(k):
        pr = prod_bound(pr, pr)
    return pr


def climb(pr, k):
    le = pa(15, D.data(pr)[1])
    for _ in range(k):
        le = le_le(le, D.factor(pr, D.data(pr)[1]))
        pr = span.pos2(pr)
    return le


def alphabet(v):
    return add(twice(v), twice(twice(v)))


def rows(v):
    return mul(alphabet(v), v)


def cube(t):
    return mul(mul(t, t), t)


def init2(path):
    global Z, O, h, B, U, m, K, pars, unit, low, block, threshold, dbl
    A.init0(path)
    Z, O, h, B, U, m, K, pars = A.Z, A.O, A.h, A.B, A.U, A.m, A.K, A.pars
    unit = rep(O, 3)
    low = rep(O, 10)
    threshold = up(low, 3)
    block = rep(O, 20)
    dbl = A.dbl


def choose_y():
    x, y = vv(2390, 2)

    def data(x, y):
        return conj(Y.dy(y), LE(low, y), LE(up(y, 3), x), LT(x, up(twice(y), 3)))

    def target(x):
        return Bex(y, suc(x), data(x, y))

    def I(x):
        return IF(LE(threshold, x), target(x))
    power = Y.dy_one()
    for _ in range(10):
        power = use(at(dbl, D.data(proj(power, 0))[1]), power)
    pos = proj(power, 0)
    cost = climb(pos, 3)
    base = intro(LE(threshold, Z), absurd(hyp(LE(threshold, Z)), lt_le(pos, cost), target(Z)))

    def more(py):
        a, b = py, twice_pos(py)
        less = add_pos_left(D.data(py)[1], py)
        for _ in range(3):
            less, a, b = span.sq_strict(less, a, b), span.pos2(a), span.pos2(b)
        return less

    def output(q, py, lo, fit, gap):
        limit = D.bounded_succ(le_le(climb(proj(py, 0), 3), fit))
        return give(target(suc(x)), q, limit, pack(py, lo, fit, gap))

    def initial(eq):
        return output(low, power, pa(15, low), same_le(eq), L(eq, more(pos)))

    def proceed(lt):
        found = use(hyp(I(x)), D.from_succ(threshold, x, lt))

        def decide(ly, record):
            dy, lo, fit, high = split(record, 4)

            def same(lt):
                return output(y, dy, lo, le_le(fit, weak_lt(at(D.gt, x))), lt)

            def grow(eq):
                py = proj(dy, 0)
                return output(twice(y), use(at(dbl, y), dy), le_le(lo, D.in_sum(y, y)),
                         same_le(flip(eq)), L(flip(eq), more(twice_pos(py))))
            return with_le(D.discard(x, up(twice(y), 3), high), same, grow)
        return get(found, y, decide)
    guard = hyp(LE(threshold, suc(x)))
    return induction(x, I(x), base, intro(guard.f, with_le(guard, proceed, initial)))


def bounds():
    x, y, q, g, J = vv(2395, 5)
    dy = hyp(Y.dy(y))
    lo = hyp(LE(low, y))
    fit = hyp(LE(up(y, 3), x))
    high = hyp(LT(x, up(twice(y), 3)))
    pq = hyp(LT(Z, q))
    cap = hyp(LE(q, up(x, 11)))
    py = proj(dy, 0)
    q32 = up(q, 5)
    ratio = le_le(cap, powerbound(weak_lt(high), 11))
    # q^33 <= q^48 <= ((2y)^3)^(2^18) <= y^(2^20)
    a, b = vv(2400, 2)
    law = gens([a, b], P.identity_eq(up(mul(a, b), 1), mul(up(a, 1), up(b, 1))))
    eq = refl(cube(q))
    for k in range(4):
        eq = trans(lift(eq, lambda t: mul(t, t)), at(law, up(q, k + 1), up(q, k)))
    cubed = prod_bound(prod_bound(ratio, ratio), ratio)
    law0 = gen(a, P.identity_eq(cube(mul(a, a)), mul(cube(a), cube(a))))
    eq1 = refl(cube(twice(y)))
    for k in range(14):
        eq1 = trans(at(law0, up(twice(y), k)), lift(eq1, lambda t: mul(t, t)))
    wide = le_le(right(flip(eq), prod_bound(pa(15, q32), climb(pq, 4))),
               powerbound(right(eq1, cubed), 4))
    eighth = pa(15, unit)
    for k in range(3, 10):
        a = rep(O, k)
        eighth = le_le(eighth, D.in_sum(a, a))
    eighth = le_le(eighth, lo)
    t = V(2394)
    law = at(gen(t, P.identity_eq(cube(twice(t)), mul(unit, cube(t)))), y)
    law2 = at(gen(t, P.identity_eq(mul(t, cube(t)), up(t, 2))), y)
    lhs = left(flip(law), right(law2, right(pa(12, cube(y), y), left(pa(12, cube(y), unit), P.scale(cube(y), eighth)))))
    width = le_le(wide, powerbound(lhs, 18))
    assert width.f == LE(mul(q32, q), up(y, 20))
    # 2^20 <= y^2, so J <= 2^20 g <= y^3 and 6J^2 y <= y^8.
    factor = pa(10, low)
    for _ in range(10):
        t0 = W.expr[D.data(factor)[0]][2]
        factor = trans(pa(14, low, t0, t0), lift(factor, twice))
    cost = left(factor, powerbound(lo, 1))
    by = prod_bound(cost, pa(15, y))
    pp = span.pos2(py)
    small = le_le(by, le_le(
                   prod_bound(pa(15, up(y, 1)), D.factor(py, y)), D.factor(span.pos2(pp), up(y, 2))))
    guard = hyp(LE(g, y))
    span0 = hyp(LE(J, mul(block, g)))
    upto = le_le(span0, le_le(P.scale(block, guard), by))
    six = right(P.identity_eq(add(alphabet(O), twice(O)), unit), D.in_sum(alphabet(O), twice(O)))
    six = le_le(six, eighth)
    mul6 = gen(t, P.identity_eq(alphabet(t), mul(alphabet(O), t)))
    taller = left(flip(at(mul6, J)), prod_bound(six, upto))
    tight = prod_bound(prod_bound(taller, upto), pa(15, y))
    law3 = gen(t, P.identity_eq(mul(mul(mul(t, cube(t)), cube(t)), t), up(t, 3)))
    total = le_le(right(at(law3, y), tight), fit)
    assert total.f == LE(mul(rows(J), y), x)
    hs = [dy, lo, fit, high, pq, cap]
    return gens([x, y, q], intros([p.f for p in hs], pack(width, le_le(small, fit),
           gens([g, J], intros([guard.f, span0.f], total)))))


if __name__ == '__main__':
    init2(sys.argv[1])
    t = V(2393)
    W.finish(gen(t, pair(at(choose_y(), t), at(bounds(), t))))
