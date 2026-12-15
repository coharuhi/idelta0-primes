"""Pay the rounding fee from the actual J bound in the S175 family."""
from source175 import *
from raised import grow_le
from large_normal import setup_normal


def prove():
    x, J, s = vv(827, 3)
    O = W.O
    c, e = precision(x, J)
    d = rep(x, 8)
    hs = [LE(floor175(), x), LE(J, x), LE(s, upper_scale(x))]
    floor, length, scale = map(hyp, hs)
    block = doubled(O, 10)
    pb = pa(6)
    for _ in range(10):
        pb = twice_pos(pb)
    # 2^20 = (2^10)^2. Do not write a numeral with a million successors.
    a = O
    ident = pa(10, block)
    for _ in range(10):
        ident = trans(pa(14, block, a, a), lift(ident, twice))
        a = twice(a)

    def climb(pos, i, j):
        return grow_le(lt_le(pos, grow_le(pos, i)), j - i)
    short = le_le(grow_le(pb, 3), floor)
    px = lt_le(pb, short)
    base = doubled(O, 5)
    _, _, derive = setup_normal()
    k = derive(num(25), base, pa(5, num(7)))
    for _ in range(5):
        k = le_le(k, D.in_sum(D.data(k)[0], D.data(k)[0]))
    small = le_le(k, short)
    coeff = derive(num(12), block, k, pa(5, num(13)))
    coeff = le_le(coeff, grow_le(pb, 1))
    first = le_le(prod_bound(coeff, same_le(flip(ident))), le_le(climb(pb, 2, 3), floor))
    _, adj, _ = setup_normal([doubled(O, 20)])
    block0 = doubled(O, 20)
    cost0 = twice(mul(six(block0), J))
    overhead = le_le(adj(prod_bound(first, length), cost0, rep(x, 1)), climb(px, 1, 8))
    # D + 12 J^2 (D + 12*2^20 J) <= (1 + 24 x^2) D <= x^64 D.
    E = add(d, cost0)
    _, adj, derive = setup_normal([d, E])
    fee = adj(prod_bound(P.scale(num(12), prod_bound(length, length)), D.plus_l(d, overhead)),
            twice(mul(mul(six(J), J), E)), mul(mul(num(24), rep(x, 1)), d))
    x2 = rep(x, 1)
    control = le_le(small, grow_le(px, 1))
    one = le_le(use(pa(7, x), px), grow_le(px, 1))
    inner = derive(add(O, mul(num(24), x2)), rep(x, 2), one, P.scale(x2, control))
    top = le_le(inner, climb(px, 2, 6))
    estimate = le_le(D.plus_l(d, fee), adj(P.scale(d, top), add(d, D.data(fee)[0]), mul(rep(x, 6), d)))
    x6, x7 = rep(x, 6), rep(x, 7)
    assoc = combine(flip(pa(11, mul(x7, x6), x6, d)), lift(pa(11, x7, x6, x6), lambda z: mul(z, d)))
    full = right(assoc, prod_bound(scale, estimate))
    assert full.f == LE(mul(s, e), c)
    positive = lt_le(px, grow_le(px, 9))
    return gens([x, J, s], intros(hs, pair(positive, full)))


if __name__ == '__main__':
    run(prove)
