"""Interleave rows below sqrt(M) in the exact two-lane layout of the variance proof."""
from index_product import *


def rows(x):
    return add(x, twice(W.O))


def address(i, odd):
    return add(twice(i), W.O if odd else W.Z)


def row_hs(N, A0, M, v, x, F=R):
    return [LT(W.Z, A0), *numbering(N, A0, F), LE(M, N), EQ(mul(v, v), M), position(A0, rows(x), v, F)]


def prove(order0, product):
    N, A0, M, v, x, d, i, j, e = vv(2182, 9)
    h = rows(x)
    n = twice(h)
    hs = row_hs(N, A0, M, v, x)
    pa0, first, total, one, step, le, sq, root = map(hyp, hs)
    common = [pa0, first, total, one, step]
    full, order = split(law(order0, N, A0, *common))
    times = law(product, N, A0, *common)
    dv, lh, _ = split(root, 3)

    def loc(i, d):
        return position(A0, i, d)
    lv = le_le(right(sq, D.factor(proj(dv, 0), v)), le)

    def squared(d, i, ld, p, small):
        dd, li, _ = split(p, 3)
        return law(times, d, dd, d, under(ld), i, li, i, li, p, p, small)
    top = rw(sq, lambda t: loc(n, t), squared(v, h, lv, root, left(flip(sq), le)))

    def complete(d, i, ld, p):
        return split(law(full, d, under(ld), i, split(p, 3)[1], p))
    all0, under0 = complete(M, n, le, top)
    k, l, a, b = vv(3055, 4)
    lk, la, lb, ca, cb = map(hyp, [LT(k, n), LT(a, M), LT(b, M), loc(k, a), loc(k, b)])
    each = intro_all([(k, n)], get(inst(all0, k, lk), a, lambda la, p: give(Bex(a, M, AND(dy(a), loc(k, a))), a, la, pair(proj(p, 0), p))))

    def bad(a, b, la, lb, ca, cb, lt):
        lk = split(ca, 3)[1]
        opposite = law(order, a, under(weak_lt(lt_le(la, le))), b, under(weak_lt(lt_le(lb, le))), k, lk, k, lk, ca, cb)
        return reject(use(proj(opposite, 0), lt), EQ(V(3057), V(3058)))
    unique = tri(a, b, lambda t: bad(a, b, la, lb, ca, cb, t), lambda s: s, lambda t: bad(b, a, lb, la, cb, ca, t))
    same = intro_all([(k, n), (a, M), (b, M)], intros([ca.f, cb.f], unique))
    other = hyp(loc(l, a))
    distinct = intro_all([(k, n), (l, n), (a, M)], intros([ca.f, other.f], compare_index(one, a, k, l, weak_lt(lt_le(la, le)), ca, other)))
    assert [p.f for p in (each, same, distinct)] == layout(M, n, loc)
    f, g = complete(v, h, lv, root)
    ld, dd, li, p = map(hyp, [LT(d, v), dy(d), LT(i, h), loc(i, d)])
    small = lt_le(ld, lv)

    def present(p):
        _, li, idx = split(p, 3)
        lt = law(g, d, ld, i, li, dd, idx)
        return give(Bex(i, h, loc(i, d)), i, lt, p)
    cover = intro_all([(d, v)], intro(dd.f, at_mask(total, d, dd, weak_lt(small), i, present)))
    pd = proj(p, 0)
    twice0 = spacing(d, v, pd, dv, ld)
    upper = right_lt(sq, le_lt(left(distribute_right(d, d, d), D.times_r(twice0, proj(pd, 0))), D.mul_l(proj(dv, 0), ld)))
    left0 = le_lt(D.in_sum(mul(d, d), mul(d, d)), upper)
    low = squared(d, i, weak_lt(small), p, weak_lt(lt_le(left0, le)))
    even = rw(flip(pa(1, twice(i))), lambda a: loc(a, coord(d, False)), low)
    odd = next_pos(step, coord(d, False), twice(i), A0, lt_le(left0, le), low)
    next0 = next_pos(step, d, i, A0, small, p)
    test = law(order, twice(d), under(le_le(twice0, lv)), v, under(lv), suc(i), split(next0, 3)[1], h, lh, next0, root)
    link = intro_all([(i, h), (d, v)], intro(p.f, pack(left0, even, upper, odd, next0, test)))
    return gens([N, A0, M, v, x], intros(hs, pack(top, each, same, distinct, f, cover, link)))
right_lt = H


if __name__ == '__main__':
    certify(prove)
