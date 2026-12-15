"""Average over all affine labels. The error after normalizing by K s is at most q^-30."""
from initial_shift import *


def affine_near(B, b, v):
    return deviation(multiply(B.P, B.K, b), mul(B.P, v), B.A)


def lower_scale(B, positive, p):
    return le_le(prod_bound(D.factor(positive, B.Q), pa(15, W.expr[D.data(p)[1]][2])),
                 setup_normal()[1](p, mul(mul(B.q, B.Q), W.expr[D.data(p)[1]][2]), D.data(p)[0]))


def prove():
    q, n, w, T, b, i, p, v = vs = vv(1160, 8)
    B = Bill(q, n, w)
    hs = [*B.assumptions(T), *mean_terms(B, T, b, i, p), deviation(v, mul(w, p), B.F)]
    *args, margin = map(hyp, hs)
    pq = positive_q(q, args[0])
    shift = law(previous('initial_shift'), *vs[:7], *args)
    price = split(law(previous('edge_price'), *vs[:4], *args[:3]), 4)[1]
    norm, adj, derive = setup_normal()
    charge = lower_scale(B, pq, price)
    cap = derive(twice(W.O), q, args[0], pa(5, num(10)))

    def side(k):
        a, b0 = terms(parts(affine_near(B, b, v), 2)[k])
        tmp = derive(mul(q, a), mul(q, b0), P.scale(w, proj(shift, k)), P.scale(B.Q, proj(margin, 1 - k)), charge, P.scale(B.A, cap))
        return cancel_times(pq, tmp)
    return gens(vs, intros(hs, pair(side(0), side(1))))


if __name__ == '__main__':
    run(prove)
