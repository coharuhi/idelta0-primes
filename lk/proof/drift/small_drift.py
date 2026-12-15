"""Pay the whole drift over the clock. The numerical factor 8192 is written as thirteen doublings."""
from dyadic_drift import *


def prove():
    q, x, w = vs = vv(1110, 3)
    n = row(x)
    hs = [LE(num(12), q), LT(n, rep(q, 3))]
    low, short = map(hyp, hs)
    norm, adj, derive = setup_normal()
    pq = lt_le(pa(6), derive(W.O, q, low, pa(5, num(11))))
    step = growth_le(low, 1)
    small = le_le(short_rows(x), weak_lt(short))
    # 88+16x <= 104 q^8 <= q^10.
    row0 = derive(add(num(88), mul(num(16), x)), mul(num(104), rep(q, 3)),
                  P.scale(num(16), small), P.scale(num(88), use(pa(7, rep(q, 3)), lt_le(pq, grow_le(pq, 3)))))
    coeff = derive(num(104), rep(q, 1), step, pa(5, num(40)))
    bound = le_le(row0, adj(prod_bound(coeff, pa(15, rep(q, 3))), mul(num(104), rep(q, 3)), power(q, 10)))
    # Factor 2^13 into 2^7 and 2^6, each at most q^2.
    def two(k):
        a = W.O
        for _ in range(k):
            a = twice(a)
        return a
    seven = derive(two(7), rep(q, 1), step, pa(5, num(16)))
    six = derive(two(6), rep(q, 1), step, pa(5, num(80)))
    # Shift the constant by six doublings rather than expanding 8192.
    scaled = seven
    for _ in range(6):
        scaled = plus_bounds(scaled, scaled)
    rhs = rep(q, 1)
    eq0 = Y.one_l(rhs)
    for k in range(6):
        eq0 = trans(distribute_right(two(k), two(k), rhs), lift(eq0, twice))
    size = le_le(right(flip(eq0), scaled), prod_bound(six, pa(15, rhs)))
    price = full_price(q, drift_price(x, mul(w, twice(W.O))))
    power2 = derive(twice(W.O), q, low, pa(5, num(10)))
    full = prod_bound(prod_bound(size, pa(15, q)), prod_bound(weak_lt(short), prod_bound(bound, prod_bound(pa(15, w), power2))))
    charge = setup_normal([drift_scale()])[1](full, price, mul(w, power(q, 24)))
    paid = setup_normal([drift_scale()])[1](P.scale(power(q, 40), charge), mul(power(q, 40), price), mul(w, rep(q, 6)))
    return gens(vs, intros(hs, paid))


if __name__ == '__main__':
    run(prove)
