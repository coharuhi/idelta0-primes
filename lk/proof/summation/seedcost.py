"""Pay the first design's seed count for Q = 6 * 2^20."""
from actual import *
import span


def power6(x):
    y = span.up(x, 1)
    return mul(y, mul(y, y))


def build():
    h, q = vs(2296, 2)
    ph = hyp(LT(W.Z, h))
    pq = hyp(LT(W.Z, q))
    cap = hyp(LE(q, span.up(h, 11)))
    r = span.up(q, 5)
    N = mul(r, q)

    def repeated(a, count):
        for _ in range(count):
            a = prod_bound(a, a)
        return a

    def climb(pos, steps):
        l = pa(15, D.data(pos)[1])
        for _ in range(steps):
            l = le_le(l, D.factor(pos, D.data(pos)[1]))
            pos = span.pos2(pos)
        return l
    pr = pq
    for _ in range(5):
        pr = span.pos2(pr)
    size = le_le(prod_bound(pa(15, r), climb(pq, 5)), repeated(cap, 6))
    pN = L(pa(9, r), D.mul_l(pr, pq))
    base = span.up(N, 20)
    p0 = pN
    for _ in range(21):
        p0 = span.pos2(p0)
    extra = prod_bound(D.factor(p0, D.data(p0)[1]), pa(15, span.up(base, 2)))
    price = le_le(extra, repeated(size, 23))
    p = ph
    for _ in range(40):
        p = span.pos2(p)
    final = le_le(price, climb(p, 2))
    assert final.f == LE(power6(base), span.up(h, 42))
    return gens([h, q], intros([ph.f, pq.f, cap.f], final))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(build())
