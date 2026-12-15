"""Synchronize places at radices A and 2A. No appeal to a total power function."""
from polybase import *
from large_normal import setup_normal
from advance_rank import mult
from definitions import Least
from domains import rank
from raised import rep, growth_le, grow_dy


def mark(a, x):
    return W.sub(Y.mark(x), Y.q, a)


def tick(a, d, x):
    return AND(mark(a, x), mark(twice(a), mul(d, x)))


def clock(a, d):
    return Least(lambda x: tick(a, d, x))


def marked_product(prod):
    a, x, y, i, j = vv(3600, 5)
    O = W.O
    big = hyp(LT(O, a))
    mx, my = map(hyp, [mark(a, x), mark(a, y)])
    dx, sx = split(mx)
    dy0, sy = split(my)
    xy = mul(x, y)
    norm, adj, derive = setup_normal()

    def combine_tags(li, ex, lj, ey):
        # If x-1=(A-1)i and y-1=(A-1)j, then xy-1=(A-1)(i+xj).
        j1 = derive(suc(j), y, same_le(flip(ey)), P.scale(j, D.discard(O, a, big)))
        bound = derive(add(i, mul(x, j)), xy, last_le(li), P.scale(x, j1))
        value = add(i, mul(x, j))
        lhs, rhs = add(xy, value), add(O, mul(a, value))

        def direction(lhs, rhs, ex, ey):
            return derive(lhs, rhs, same_le(ex), P.scale(x, same_le(ey)))
        exact = D.anti(direction(lhs, rhs, ex, ey), direction(rhs, lhs, flip(ex), flip(ey)))
        return give(W.sub(Y.witness(xy), Y.q, a), value, under(bound), exact)
    tag = get(sx, i, lambda *ar: get(sy, j, lambda *bs: combine_tags(*ar, *bs)))
    return gens([a, x, y], intros([big.f, mx.f, my.f], pair(mult(prod, dx, dy0), tag)))


def prove():
    a, d, e, x, y, h, k = vv(3610, 7)
    O = W.O
    big, da = map(hyp, [LT(O, a), dy(a)])
    pa0 = proj(da, 0)
    b = twice(a)
    db = dbl(a, da)
    high = lt_le(big, D.in_sum(a, a))
    product = marked_product(Y.products())

    def start(r):
        return at(gen(Y.q, Y.mark_one()), r)
    unit = pair(start(a), rw(flip(pa(10, O)), lambda v: mark(b, v), start(b)))

    def first(r, dr):
        low = under(use(pa(7, r), proj(dr, 0)))
        val = eq(add(r, O), add(O, mul(r, O)))
        return pair(dr, give(W.sub(Y.witness(r), Y.q, r), O, low, val))
    twin = pair(first(a, da), rw(flip(Y.prod2(a)), lambda v: mark(b, v), first(b, db)))
    tx, ty = map(hyp, [tick(a, d, x), tick(a, e, y)])
    p = law(product, a, x, y, big, proj(tx, 0), proj(ty, 0))
    q = law(product, b, mul(d, x), mul(e, y), high, proj(tx, 1), proj(ty, 1))
    value = eq(mul(mul(d, x), mul(e, y)), mul(mul(d, e), mul(x, y)))
    both = gens([d, e, x, y], intros([tx.f, ty.f], pair(p, rw(value, lambda u: mark(b, u), q))))
    advance = law(both, twice(O), d, a, x, twin, tx)
    up = gens([d, x], intro(tx.f, rw(Y.prod2(d), lambda u: tick(a, u, mul(a, x)), advance)))
    # Strip one A and one 2A. If x=1 the second mark lies strictly between 1 and 2A.
    prev = E0.theorem()
    pd, short, current = map(hyp, [LT(W.Z, d), LT(d, a), tick(a, twice(d), x)])
    left0, right0 = split(current)
    goal = Bex(h, x, AND(EQ(mul(a, h), x), tick(a, d, h)))

    def one(ex):
        val = trans(lift(flip(ex), lambda v: mul(twice(d), v)), pa(10, twice(d)))
        second = rw(val, lambda v: mark(b, v), right0)
        lower = le_lt(use(pa(7, d), pd), add_pos_left(d, pd))

        def contradiction(_, data):
            e1, mk = split(data)
            upper = right(e1, right(pa(12, k, b), D.factor(proj(proj(mk, 0), 0), b)))
            return absurd(twice_lt(short), upper, goal)
        return get(law(prev, b, twice(d), high, db, second, lower), k, contradiction)

    def many(large):
        def read(lh, data):
            ex, mh = split(data)
            calc = combine(eq(mul(b, mul(d, h)), mul(twice(d), mul(a, h))), lift(ex, lambda v: mul(twice(d), v)))
            second = rw(flip(calc), lambda v: mark(b, v), right0)
            ph = proj(proj(mh, 0), 0)
            lower = lt_le(high, right(pa(12, mul(d, h), b), D.factor(lt_le(ph, D.factor(pd, h)), b)))

            def shrink(_, info):
                ey, mk = split(info)
                reduced = rw(cancel_product(proj(db, 0), ey), lambda v: mark(b, v), mk)
                return give(goal, h, lh, pair(ex, pair(mh, reduced)))
            return get(law(prev, b, mul(b, mul(d, h)), high, db, second, lower), k, shrink)
        return get(law(prev, a, x, big, da, left0, large), h, read)
    back = gens([d, x], intros([pd.f, short.f, current.f], with_le(use(pa(7, x), proj(proj(left0, 0), 0)), many, one)))
    return gen(a, intros([big.f, da.f], pack(unit, both, up, back)))


if __name__ == '__main__':
    main(prove)
