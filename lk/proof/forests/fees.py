"""One polynomial fee covers the singleton, all short unions, and top coverage."""
from height import *
from precision import sizes
from advance_rank import mult


def price(q, g):
    return mul(power(q, 19), g)


def prove():
    b, q, J, Q, d, g, n = vv(1410, 7)
    Z, O = W.Z, W.O
    _, C, A, e = sizes(q, d)
    D0 = depth(q, J)
    hs = [LE(num(12), q), LE(suc(J), q), smooth.dy(q), smooth.dy(Q), LT(b, mul(Q, twice(q))), LE(price(q, g), d)]
    big, thin, dy, dQ, hi, paid = map(hyp, hs)
    eq, adj, derive = setup_normal()
    prod = smooth.products()

    def power0(k):
        if k == 1:
            return dy
        l = power0(k // 2)
        s = mult(prod, l, l)
        return s if k % 2 == 0 else mult(prod, dy, s)
    dC = mult(prod, power0(2), power0(12))
    dtop = mult(prod, dC, dQ)
    pq = proj(dy, 0)

    def climb(a, b):
        old = pa(15, power(q, a))
        for k in range(a, b):
            old = le_le(old, adj(D.factor(pq, power(q, k)), power(q, k), power(q, k + 1)))
        return old
    less = adj(D.factor(proj(dQ, 0), C), C, mul(C, Q))
    four = derive(num(4), q, big, pa(5, num(8)))
    capacity = derive(twice(b), mul(C, Q), weak_lt(hi), weak_lt(hi), P.scale(mul(Q, q), four), P.scale(Q, climb(2, 14)))
    dsmall = adj(D.factor(proj(power0(4), 0), d), d, e)
    # J+14 <= 3q, n+1 <= 2q^2, so the total coefficient is at most 6q^18.
    triple = derive(add(J, num(14)), mul(num(3), q), weak_lt(lt_le(at(D.gt, J), thin)), big, big, pa(5, num(10)))
    n0 = hyp(LE(n, square(q)))
    one = use(pa(7, square(q)), proj(power0(2), 0))
    twice0 = derive(suc(n), twice(square(q)), n0, one)
    cap = derive(num(6), q, big, pa(5, num(6)))

    def fee(n):
        return mul(C, mul(D0, add(g, mul(n, g))))
    step = derive(fee(n), d, P.scale(mul(C, mul(D0, g)), twice0),
        P.scale(mul(C, mul(q, mul(twice(square(q)), g))), triple), P.scale(mul(power(q, 18), g), cap), paid)
    rule = gen(n, intro(n0.f, step))
    point = adj(use(at(rule, Z), pa(5, square(q))), mul(C, mul(D0, g)), d)
    return gens([b, q, J, Q, d, g], intros(hs, pack(dC, dtop, less, capacity, dsmall, point, rule)))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
