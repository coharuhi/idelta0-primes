"""Charge both signed variances, the two displacements and the aligned comparison."""
from affine_shift import *


def joint_near(B, b, d, v):
    return LE(multiply(B.P, B.s, v), add(multiply(B.P, B.K, b, d), B.H))


def interaction(B, p, r, v, j, k, l, m):
    return product_estimate(B.n, B.C, mul(B.K, B.f), B.e, mul(B.L, B.f), B.s, B.D, p, r, v, j, k, l, m)


def prove():
    q, n, w, T, b, i, p, d, o, r, v, j, k, l, m = vs = vv(1160, 15)
    B = Bill(q, n, w)
    hs = [*B.assumptions(T), *mean_terms(B, T, b, i, p), *mean_terms(B, T, d, o, r),
        LE(b, B.s), LE(r, B.C), small_variance(q, B.D, B.C, j, k), small_variance(q, B.D, B.C, l, m),
        interaction(B, p, r, v, j, k, l, m)]
    low, short, drift, *rest = map(hyp, hs)
    l0, l1, r0, r1, lb, lr, var0, var1, product = rest
    pq = positive_q(q, low)

    def shift(a, i, p, start, end):
        return proj(law(previous('initial_shift'), q, n, w, T, a, i, p, low, short, drift, start, end), 1)
    first, second0 = shift(b, i, p, l0, l1), shift(d, o, r, r0, r1)
    price = split(law(previous('edge_price'), q, n, w, T, low, short, drift), 4)[2]
    charge = lower_scale(B, pq, price)
    norm, adj, derive = setup_normal()
    delta = derive(multiply(B.Q, p, r), add(multiply(B.Q, B.K, b, d), twice(B.H)),
        P.scale(r, first), P.scale(mul(w, b), second0), P.scale(B.C, lr), P.scale(mul(B.C, w), lb))
    # 16 units from drift, two from variance, one from the seven-tree comparison.
    factor = multiply(num(8), B.D, q)
    positive = positive_mul(positive_mul(lt_le(pa(6), derive(W.O, num(8), pa(5, num(7)))), lt_le(pq, grow_le(pq, 7))), pq)
    enough = derive(num(19), mul(num(8), q), P.scale(num(8), low), pa(5, num(77)))
    a0, b0 = terms(joint_near(B, b, d, v))
    paid = derive(mul(factor, a0), mul(factor, b0), P.scale(B.Q, product),
        P.scale(anchor(B.D), delta), var0, var1, charge, P.scale(B.cost, enough))
    return gens(vs, intros(hs, cancel_times(positive, paid)))


if __name__ == '__main__':
    run(prove)
