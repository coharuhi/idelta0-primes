"""Every legal index also fits in one advice digit."""
from rankfactor import *
from actual import prod_bound
from price import rep


def prove():
    h, b, u, m = Rk.h, Rk.B, Rk.U, Rk.m
    t, ell, x, i, y, j, z = vv(2750, 7)
    Z, O = W.Z, W.O
    frame = Rk.conditions()
    ge = hyp(LT(rep(O, 6), t))
    mh = hyp(LT(t, m))
    low = hyp(LE(ell, t))
    height = hyp(EQ(rep(h, 5), t))
    small = hyp(LE(h, O))
    sm = small
    for _ in range(5):
        sm = plus_bounds(sm, sm)
    limit = right(pa(3, rep(O, 5), rep(O, 5)), D.in_sum(rep(O, 5), rep(O, 5)))
    hh = prove_by_contra(small.f, ge, le_le(left(height, sm), limit))
    prior = X.prior

    def select(lx, p):
        def step(i, e):
            eq = trans(pa(3, i, O), e)
            tag = rw(flip(eq), lambda a: Rk.rank(a, x), p)
            size = L(flip(eq), Rk.smaller)
            child = apply(at(prior, i, x), size, tag)

            def got(ly, info):
                eq1, smaller = split(info)
                pos = use(at(D.pred, Z, i), L(flip(Y.zero_l(O)), H(flip(eq), hh)))

                def step2(j, f):
                    ej = trans(pa(3, j, O), f)
                    old = rw(flip(ej), lambda a: Rk.rank(a, y), smaller)
                    after = apply(at(prior, j, y), L(flip(ej), lt_trans(at(D.gt, i), size)), old)

                    def last(lz, d):
                        eq2, rank = split(d)
                        fact0 = combine(pa(11, b, b, z), lift(eq2, lambda s: mul(b, s)), eq1)
                        cap = right(trans(pa(12, z, mul(b, b)), fact0), D.factor(proj(proj(rank, 0), 0), mul(b, b)))
                        return le_le(cap, D.from_succ(x, u, lx))
                    return get(after, z, last)
                return Y.gap_le(O, i, j, use(pa(7, i), pos), step2)
            return get(child, y, got)
        return Y.gap_le(O, h, i, weak_lt(hh), step)
    price = get(Rk.endpoint, x, select)
    mb = H(flip(Rk.base), at(D.gt, m))
    tb = weak_lt(lt_trans(mh, mb))
    hb = weak_lt(lt_trans(Rk.smaller, mb))
    word = le_le(prod_bound(le_le(low, tb), hb), price)
    big = lt_le(lt_trans(hh, lt_trans(Rk.smaller, mb)), le_le(D.factor(Rk.pB, b), price))
    return gens([h, b, u, m, t, ell], intros([*frame, ge.f, mh.f, low.f, height.f], pack(big, word, price)))


if __name__ == '__main__':
    init_rank(sys.argv[1])
    W.finish(prove())
