"""Both arithmetic graphs are total and single-valued, with unrestricted dyadic bit laws."""
from polybase import *


def prove():
    x, y = vv(2660, 2)
    i = V(2623)
    plus = instpred('bitgraph', lambda j: xor(bit(j, x), bit(j, y)))
    times = instpred('bitgraph', lambda j: coeff(x, y, j))
    di = hyp(dy(i))
    off = hyp(LT(add(x, y), i))
    l = blank(i, x, di, le_lt(D.in_sum(x, y), off))
    r = blank(i, y, di, le_lt(right(pa(3, y, x), D.in_sum(y, x)), off))
    unsupported = gen(i, intros([di.f, off.f], both_false(l, r)))
    vanish = proj(at(previous('coefficient'), x, y), 0)
    vanish = gen(i, at(vanish, i))
    return gens([x, y], pair(law(plus, add(x, y), unsupported), law(times, mul(x, y), vanish)))


if __name__ == '__main__':
    main(prove)
