"""A single linear threshold fits in both the short length and the second coding digit."""
from linear_tests import *


def prove():
    h, x = vv(1682, 2)
    q = radix(up(h))
    n = row(x)
    w, s, D0, K = rep(q, 15), rep(q, 6), rep(q, 7), rep(q, 16)
    c = mul(w, s)
    f = twice(W.O)
    hs = [LE(num(14), h), LE(num(12), q), LT(n, rep(q, 3))]
    low, small, depth = map(hyp, hs)
    space = law(previous('test_space'), h, x, low, small, depth)
    high, room, cut, wide, *rest = split(space, 43)
    pq = lt_le(pa(6), setup_normal()[2](W.O, q, small, pa(5, num(11))))
    pw = lt_le(pq, grow_le(pq, 15))
    ps = lt_le(pq, grow_le(pq, 6))
    pc = L(pa(9, w), D.mul_l(pw, ps))
    fits = le_le(le_le(D.factor(pc, c), D.in_sum(mul(c, c), mul(c, c))), cut)
    cheap = prod_bound(P.scale(w, grow_le(ps, 1)), pa(15, f))
    fee = right(trans(lift(pa(12, w, D0), lambda z: mul(z, f)), pa(11, D0, w, f)), cheap)
    out = pack(le_le(fits, high), le_le(fits, room), lt_le(pq, grow_le(pq, 7)), fee, wide, *rest[4:12], *rest[13:21])
    return gens([h, x], intros(hs, out))


if __name__ == '__main__':
    run(prove)
