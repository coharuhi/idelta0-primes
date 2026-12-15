"""A rank witness x at k pays for every dyadic d <= k+2 with places <= A*x."""
from clockmarks import *


def exists(a, d, t):
    v = V(3622)
    return Bex(v, suc(t), tick(a, d, v))


def covers(a, r, t):
    d = V(3630)
    return Ball(d, suc(r), IF(dy(d), exists(a, d, t)))


def covered(p, d, dd, le):
    return use(inst(p, d, under(le)), dd)


def extend_t(a, d, t, p, le):
    v = V(3631)
    return get(p, v, lambda lv, h: give(exists(a, d, t), v, under(le_le(last_le(lv), le)), h))


def prove():
    h, B, m, U, a, k, x, y, u, v = vv(3632, 10)
    Z, O = W.Z, W.O
    hs = [LT(h, m), EQ(B, suc(m)), dy(B), LT(O, a), dy(a), LE(a, B)]
    small, base, db, big, da, room = map(hyp, hs)
    pa0 = proj(da, 0)
    prev = law(previous('rank_step'), h, B, m, small, base, db)
    unit, _, up, _ = split(law(previous('clockmarks'), a, big, da), 4)
    d = V(3630)
    dd = hyp(dy(d))

    def radius(i):
        return suc(suc(i))

    def table(i, x):
        return covers(a, radius(i), mul(a, x))

    def inv(i):
        return IF(LE(i, h), Ball(x, suc(U), IF(rank(B, m, i, x), table(i, x))))
    lx = hyp(LT(x, suc(U)))
    ax = mul(a, x)

    def wrap(i, calc):
        cur = hyp(rank(B, m, i, x))
        px = proj(proj(cur, 0), 0)
        pd = proj(dd, 0)
        ld = hyp(LT(d, suc(radius(i))))
        fit = right(pa(12, x, a), D.factor(px, a))

        def one(e):
            found = rw(e, lambda n: tick(a, n, O), unit)
            return give(exists(a, d, ax), O, under(le_le(use(pa(7, a), pa0), fit)), found)
        output = with_le(use(pa(7, d), pd), lambda gt: calc(cur, fit, last_le(ld), gt), one)
        all0 = intro_all([(d, suc(radius(i)))], intro(dd.f, output))
        return intro(LE(i, h), intro_all([(x, suc(U))], intro(cur.f, all0)))

    def zero(cur, fit, le, gt):
        two = twice(O)
        hit = D.anti(D.discard(O, d, gt), right(eq(radius(Z), two), le))
        tick2 = rw(pa(10, a), lambda t: tick(a, two, t), law(up, O, O, unit))
        return give(exists(a, d, ax), a, under(fit), rw(hit, lambda i: tick(a, i, a), tick2))

    def next0(cur, fit, le, gt):
        short = hyp(LE(suc(k), h))
        ih = use(hyp(inv(k)), le_le(weak_lt(max0(k)), short))

        def shrink(_, factor):
            du = use(at(row.half, u), rw(flip(factor), dy, dd))
            lt = H(factor, add_pos_left(u, proj(du, 0)))
            lu = last_le(lt_le(lt, le))

            def prior(ly, data):
                exact, ry = split(data)
                past = use(inst(ih, y, lt_trans(ly, lx)), ry)

                def lift_one(lv, mv):
                    anew = rw(factor, lambda n: tick(a, n, mul(a, v)), law(up, u, v, mv))
                    # v <= A*y <= B*y = x.
                    lo = le_le(last_le(lv), right(exact, D.times_r(room, proj(proj(ry, 0), 0))))
                    return give(exists(a, d, ax), mul(a, v), under(P.scale(a, lo)), anew)
                return get(covered(past, u, du, lu), v, lift_one)
            return get(law(prev, k, x, le_lt(short, small), cur), y, prior)
        return get(Y.is_even(dd, gt), u, shrink)
    at_h = use(at(induction(k, inv(k), wrap(Z, zero), wrap(suc(k), next0)), h), pa(15, h))
    top = hyp(Bex(x, suc(U), rank(B, m, h, x)))

    def final(lx, rx):
        p = use(inst(at_h, x, lx), rx)
        ld = hyp(LT(d, suc(radius(h))))
        out = extend_t(a, d, mul(a, U), use(inst(p, d, ld), dd), P.scale(a, last_le(lx)))
        return intro_all([(d, suc(radius(h)))], intro(dd.f, out))
    return gens([h, B, m, U, a], intros([*hs, top.f], get(top, x, final)))


if __name__ == '__main__':
    main(prove)
