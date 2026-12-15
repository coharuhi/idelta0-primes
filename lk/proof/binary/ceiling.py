"""Dyadic width immediately above a given number, and global bit extensionality."""
from polybase import *


def prove():
    x, y, n, i = vv(2612, 4)
    O, Z = W.O, W.Z
    p = law(Y.scales(Y.products()), twice(O), at(D.gt, O), dbl(O, Y.dy_one()), suc(x), at(D.zgt, x))

    def take(ln, g):
        lo, info = split(g)
        return give(Bex(n, upper(x), AND(LT(x, n), dy(n))), n, H(Y.prod2(suc(x)), ln), pair(lt_le(at(D.gt, x), lo), proj(info, 0)))
    bound = gen(x, get(p, n, take))
    b = add(x, y)
    j = V(2450)
    ih = hyp(Ball(i, upper(b), IF(dy(i), iff(bit(i, x), bit(i, y)))))
    ext = previous('cube')

    def given(ln, h):
        lt, dn = split(h)
        lx = le_lt(D.in_sum(x, y), lt)
        ly = le_lt(right(pa(3, y, x), D.in_sum(y, x)), lt)
        point = inst(ih, j, lt_trans(hyp(LT(j, n)), ln))
        return law(proj(law(ext, n, dn), 1), x, lx, y, ly, intro_all([(j, n)], point))
    return pair(bound, gens([x, y], intro(ih.f, get(at(bound, b), n, given))))


if __name__ == '__main__':
    main(prove)
