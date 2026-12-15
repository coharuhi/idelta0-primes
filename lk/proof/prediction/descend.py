"""One exact q-way subdivision, with the arithmetic invariant preserved."""
from common import *
import smooth as S


def init(path):
    global Z, O, q, t, u, x, y, h, s, j, lim
    S.init(path)
    Z, O, q = S.Z, S.O, S.q
    t, u, x, y, h, s, j, lim = map(V, range(270, 278))


def divisor():
    # If y*h=x is dyadic, h is dyadic.
    dyx = hyp(S.dy(x))
    pos, prop = split(dyx)
    mult = hyp(EQ(mul(y, h), x))
    hp = S.pos_left(pos, trans(pa(12, h, y), mult))
    a, c = S.a, S.c
    val = hyp(EQ(mul(a, c), h))
    e = combine(flip(pa(11, a, c, y)), lift(val, lambda i: mul(i, y)), pa(12, h, y), mult)
    la, lc = S.factor_bounds(pos, e)
    result = apply(inst(inst(prop, a, D.bounded_succ(la)), mul(c, y), D.bounded_succ(lc)), e, hyp(LT(O, a)))
    return gens([x, y, h], intros([dyx.f, mult.f], pair(hp, S.gens_bounded(h, result))))


def divs(a, b):
    return Bex(h, suc(b), EQ(mul(a, h), b))


def divide(half):
    # All dyadic y <= x <= lim divide x. Induct on a strict bound for y.
    def stmt(v, w):
        return chain(LE(v, w), S.dy(v), S.dy(w), divs(v, w))

    def I(i):
        return Ball(y, i, Ball(x, suc(lim), stmt(y, x)))
    le, dy, dx = map(hyp, [LE(y, x), S.dy(y), S.dy(x)])

    def close(end, result):
        return intro_all([(y, end), (x, suc(lim))], intros([le.f, dy.f, dx.f], result))
    base = close(Z, absurd(hyp(LT(y, Z)), pa(5, y), divs(y, x)))
    ih = hyp(I(j))
    lx = hyp(LT(x, suc(lim)))

    def direct(eq):
        return give(divs(y, x), x, at(D.gt, x), trans(lift(flip(eq), lambda m: mul(m, x)), S.one_l(x)))

    def second(eqj, big):
        def halves(_, ey):
            def halves2(_, ex):
                ht = use(at(half, t), rw(flip(ey), S.dy, dy))
                hu = use(at(half, u), rw(flip(ex), S.dy, dx))
                su = le_lt(right(ex, D.in_sum(u, u)), lx)
                st = H(eqj, H(ey, add_pos_left(t, proj(ht, 0))))
                lev = S.halve_le(right(flip(ex), left(flip(ey), le)))
                div = apply(inst(inst(ih, t, st), u, su), lev, ht, hu)

                def lift_back(_, th):
                    e = combine(lift(flip(ey), lambda m: mul(m, h)), distribute_right(t, t, h), lift(th, twice), ex)
                    return give(divs(y, x), h, D.bounded_succ(right(e, D.factor(proj(dy, 0), h))), e)
                return get(div, h, lift_back)
            return get(S.is_even(dx, lt_le(big, le)), u, halves2)
        return get(S.is_even(dy, big), t, halves)

    def advance(eqj):
        return with_le(use(pa(7, y), proj(dy, 0)), lambda p: second(eqj, p), direct)
    prev = apply(inst(inst(ih, y, hyp(LT(y, j))), x, lx), le, dy, dx)
    new = cases(use(at(D.last, y, j), hyp(LT(y, suc(j)))), prev, advance(hyp(EQ(y, j))))
    done = gen(lim, induction(j, I(j), base, close(suc(j), new)))
    return gens([s, t], inst(inst(at(done, t, suc(s)), s, at(D.gt, s)), t, at(D.gt, t)))
