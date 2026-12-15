"""Use the quadratic leaf ceiling, not the much larger length of the common threshold sum."""
from signed_decay import *
from precision import power
from raised import grow_le, growth_le


def square_scale(D0, c):
    return mul(D0, mul(c, c))


def leaf_ceiling(D0, c):
    return mul(num(8), square_scale(D0, c))


def top_ceiling(n, D0, c, L):
    return add(leaf_ceiling(D0, c), mul(n, mul(L, twice(W.O))))


def small_variance(q, D0, c, x, y):
    return LE(mul(power(q, 31), x), add(square_scale(D0, c), mul(power(q, 31), y)))


def prove():
    q, n, c, E, x, y, a, r = vs = vv(1390, 8)
    D0 = rep(q, 7)
    high = square_scale(D0, c)
    L = cell(mul(power(q, 10), c))
    low = LE(num(12), q)
    short = LT(n, rep(q, 3))
    charge = LE(mul(power(q, 48), E), high)
    Q = rep(q, 5)
    M = top_ceiling(n, D0, c, L)
    w = weighted(Q, M, E, x, y)
    norm, adj, derive = setup_normal()
    la, lr = LE(a, c), LE(r, c)
    total = plus_bounds(hyp(la), hyp(la))
    center = plus_bounds(hyp(lr), hyp(lr))
    leaf = mul(D0, square_terms(0, twice(a), twice(r)))
    first = adj(P.scale(D0, plus_bounds(prod_bound(total, total), prod_bound(center, center))), leaf, leaf_ceiling(D0, c))
    pq = lt_le(pa(6), derive(W.O, q, hyp(low), pa(5, num(11))))
    # n * 2 L = 4 n q^20 c^2 <= q^32 c^2 <= D c^2.
    four = derive(num(4), q, hyp(low), pa(5, num(8)))
    small = adj(prod_bound(four, weak_lt(hyp(short))), mul(num(4), n), power(q, 9))
    fit = adj(D.factor(lt_le(pq, grow_le(pq, 1)), power(q, 9)), power(q, 9), power(q, 11))
    fit2 = adj(D.factor(pq, power(q, 11)), power(q, 11), power(q, 12))
    up = le_le(small, le_le(fit, fit2))
    subtotal = adj(P.scale(mul(power(q, 20), mul(c, c)), up), mul(n, mul(L, twice(W.O))), mul(Q, mul(c, c)))
    cap = prod_bound(grow_le(lt_le(pq, grow_le(pq, 5)), 2), pa(15, mul(c, c)))
    paid = le_le(subtotal, cap)
    # 2 M + Q E <= 19 D c^2 <= 2 q D c^2.
    limit = adj(D.factor(lt_le(pq, grow_le(pq, 4)), Q), Q, power(q, 48))
    cost = le_le(prod_bound(limit, pa(15, E)), hyp(charge))
    allowed = derive(add(twice(M), mul(Q, E)), mul(num(19), high), paid, paid, cost)
    enough = derive(num(19), twice(q), hyp(low), hyp(low), pa(5, num(5)))
    final = le_le(allowed, prod_bound(enough, pa(15, high)))
    lhs, rhs = W.expr[-small_variance(q, D0, c, x, y)][2:0:-1]
    result = cancel_times(twice_pos(pq), derive(mul(twice(q), lhs), mul(twice(q), rhs), hyp(w), final))
    proofs = pair(intros([la, lr], first), intros([low, short, charge, w], result))
    return gens(vs, proofs)


if __name__ == '__main__':
    run(prove)
