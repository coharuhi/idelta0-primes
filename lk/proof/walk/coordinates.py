"""Distinct dyadic lane indices are disjoint, including across lanes."""
from geometry import *


def prove():
    i, j = vv(1911, 2)
    di, dj = map(hyp, [dy(i), dy(j)])
    prod = Y.products()

    def high(i, j, di, dj, lt):
        # 2*i^2 <= j*i < j*j.
        bound = spacing(i, j, di, dj, lt)
        lo = left(distribute_right(i, i, i), D.times_r(bound, proj(di, 0)))
        return le_lt(lo, D.mul_l(proj(dj, 0), lt))

    def fixed(odd):
        a, b = coord(i, odd), coord(j, odd)
        da = side_dy(prod, i, di, odd)

        def greater(i, j, di, dj, p):
            q = le_lt(D.in_sum(mul(i, i), mul(i, i)), high(i, j, di, dj, p))
            return twice_lt(q) if odd else q
        e = hyp(EQ(a, b))
        single = tri(i, j, lambda lt: reject(L(e, greater(i, j, di, dj, lt)), EQ(i, j)), lambda u: u,
                    lambda lt: reject(H(e, greater(j, i, dj, di, lt)), EQ(i, j)))
        return pack(da, below_coord(i, di, odd), intro(e.f, single))
    other = hyp(EQ(coord(i, True), coord(j, False)))

    def after(lt):
        return L(other, high(i, j, di, dj, lt))

    def before(ge):
        low = growth_le0(ge)
        pos = proj(side_dy(prod, i, di, False), 0)
        return H(other, le_lt(low, add_pos_left(mul(i, i), pos)))
    bad = by_cases(LT(i, j), after, before)
    cross = prove_by_contra(other.f, bad, pa(15, mul(j, j)))
    return gens([i, j], intros([di.f, dj.f], pack(fixed(False), fixed(True), cross)))


def growth_le0(le):
    i, j = D.data(le)
    return le_le(left(pa(12, j, j), right(pa(12, j, i), P.scale(j, le))), P.scale(i, le))


if __name__ == '__main__':
    certify(prove)
