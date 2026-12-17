"""Pay the first design's seed count for Q = 6 * 2^20."""
from actual import *
import span
from wide_depth import WIDE_DEPTH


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

    if WIDE_DEPTH == 39:
        # Cube first. (q^32 q)^3 = (q^32)^3 q^3 <= (q^32)^4.
        import polynomial as poly
        x, y = vs(2300, 2)

        def cube(x):
            return mul(x, mul(x, x))

        move = gens([x, y], poly.identity_eq(cube(mul(x, y)), mul(cube(x), cube(y))))
        group = gens([x], poly.identity_eq(mul(cube(x), x), span.up(x, 2)))
        square = gens([x], poly.identity_eq(cube(mul(x, x)), mul(cube(x), cube(x))))
        q3 = prod_bound(climb(pq, 1), pa(15, mul(q, q)))
        q3 = le_le(q3, climb(span.pos2(span.pos2(pq)), 3))
        price = left(flip(at(move, r, q)), prod_bound(pa(15, cube(r)), q3))
        price = right(at(group, r), price)
        # After 21 squares the left side is (N^(2^20))^6. The right
        # side is q^(2^28), which the cap bounds by h^(2^39).
        t = N
        for _ in range(21):
            price = left(flip(at(square, t)), prod_bound(price, price))
            t = mul(t, t)
        final = le_le(price, repeated(cap, 28))
        assert final.f == LE(power6(span.up(N, 20)), span.up(h, 39))
    else:
        assert WIDE_DEPTH == 42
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
