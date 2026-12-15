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


def descend(div, inherit, details=False):
    # x+l = 1+ql. From 1<x obtain 1<=l and q<=x, hence x=qh.
    # Now h<=l, so l=h+t, l=1+qt and h+t=1+qt.
    l = S.l
    pq, rad, pz, large = map(hyp, [LT(O, q), S.dy(q), S.mark(x), LT(O, x)])
    dy, tag = split(pz)
    if details:
        dy = hyp(S.dy(x))
    qp = proj(rad, 0)
    target = Bex(h, x, AND(EQ(mul(q, h), x), S.mark(h)))
    if details:
        info = Bex(s, suc(h), AND(EQ(add(h, s), add(O, mul(q, s))), EQ(add(h, s), l)))
        target = Bex(h, x, conj(EQ(mul(q, h), x), S.dy(h), info))

    def at_l(_, eq):
        def zero(e):
            fst = combine(flip(pa(1, x)), lift(e, lambda r: add(x, r)), eq,
                    lift(flip(e), lambda i: add(O, mul(q, i))), lift(pa(9, q), lambda i: add(O, i)), pa(1, O))
            return reject(H(fst, large), target)

        def positive(pos):
            def lower_proof(k, f):
                # l=1+k, x+l=1+q+qk, and k<=qk
                bad = hyp(LT(x, q))
                less = lt_le(add_lt(bad, k), D.plus_l(q, D.factor(qp, k)))
                calc = combine(lift(f, lambda i: add(x, i)), eq, lift(flip(f), lambda i: add(O, mul(q, i))),
                        lift(pa(14, q, O, k), lambda i: add(O, i)),
                        lift(pa(10, q), lambda i: add(O, add(i, mul(q, k)))))
                # x+(1+k) = 1+(x+k).
                start = combine(flip(pa(2, x, O, k)), lift(pa(3, x, O), lambda i: add(i, k)), pa(2, O, x, k))
                comp = L(combine(flip(start), calc), D.add_l(O, less))
                return prove_by_contra(bad.f, comp, pa(15, D.data(comp)[0]))
            base = S.gap_le(O, l, j, use(pa(7, l), pos), lower_proof)
            found = apply(at(div, q, x), base, rad, dy)

            def got(_, val):
                dh = apply(at(inherit, x, q, h), dy, val)
                strict = H(val, L(S.one_l(h), D.mul_lt(pq, proj(dh, 0))))
                # q*h+1 <= q*h+l=1+q*l
                ge = right(eq, D.plus_l(x, use(pa(7, l), pos)))
                bad = hyp(LT(l, h))
                over = H(pa(3, O, x), D.add_l(O, H(val, D.mul_l(qp, bad))))
                small = prove_by_contra(bad.f, over, ge)

                def difference(v, e):
                    qh = mul(q, h)
                    cond = combine(lift(val, lambda r: add(r, l)), eq,
                          lift(flip(e), lambda r: add(O, mul(q, r))),
                          lift(pa(14, q, h, v), lambda r: add(O, r)),
                          flip(pa(2, O, qh, mul(q, v))),
                          lift(pa(3, O, qh), lambda r: add(r, mul(q, v))), pa(2, qh, O, mul(q, v)))
                    tag1 = cancel_left(cond, l, add(O, mul(q, v)))
                    tag2 = trans(e, tag1)

                    def small_(pv):
                        ge = left(S.prod2(v), D.times_r(D.discard(O, q, pq), pv))
                        lt = le_lt(ge, H(flip(tag2), H(pa(3, mul(q, v), O), at(D.gt, mul(q, v)))))
                        bad = hyp(LT(h, v))
                        return prove_by_contra(bad.f, lt, weak_lt(add_lt(bad, v)))
                    fits = caseZero(v, lambda zero: left(zero, pa(5, h)), small_)
                    witness = give(info, v, D.bounded_succ(fits), pair(tag2, e)) if details else give(S.witness(h), v, D.bounded_succ(fits), tag2)
                    return give(target, h, strict, pack(val, dh, witness))
                return S.gap_le(h, l, s, small, difference)
            return get(found, h, got)
        return caseZero(l, zero, positive)
    if details:
        eq = hyp(EQ(add(x, l), add(O, mul(q, l))))
        ans = at_l(None, eq)
        return gens([q, x, l], intros([pq.f, rad.f, S.dy(x), large.f, eq.f], ans))
    return gens([q, x], intros([pq.f, rad.f, pz.f, large.f], get(tag, l, at_l)))


def theorem():
    return descend(divide(S.dy_half()), divisor())


if __name__ == "__main__":
    import sys
    init(sys.argv[1])
    W.finish(theorem())
