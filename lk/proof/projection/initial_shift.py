"""Pay the section restriction and both directions of drift before taking a product."""
from edge_price import *


def mean_terms(B, T, b, i, p):
    return [deviation(mul(B.w, b), i, B.E), deviation(mul(num(16), i), mul(num(16), p), T)]


def centered(B, b, p):
    return deviation(multiply(B.Q, B.w, b), mul(B.Q, p), B.C)


def prove():
    q, n, w, T, b, i, p = vs = vv(1160, 7)
    B = Bill(q, n, w)
    hs = [*B.assumptions(T), *mean_terms(B, T, b, i, p)]
    low, short, drift, start, end = map(hyp, hs)
    pq = positive_q(q, low)
    norm, adj, derive = setup_normal()
    tree, other, noise, time = split(law(previous('edge_price'), q, n, w, T, low, short, drift), 4)
    factor = mul(num(16), q)
    positive = positive_mul(lt_le(pa(6), derive(W.O, num(16), pa(5, num(15)))), pq)
    budget = derive(num(17), factor, P.scale(num(16), low), pa(5, num(175)))

    def side(k):
        a, b = terms(parts(centered(B, vs[4], p), 2)[k])
        tmp = derive(mul(factor, a), mul(factor, b), P.scale(mul(B.R, num(16)), proj(start, k)),
            P.scale(B.R, proj(end, k)), P.scale(num(16), tree), time, P.scale(B.C, budget))
        return cancel_times(positive, tmp)
    return gens(vs, intros(hs, pair(side(0), side(1))))


if __name__ == '__main__':
    run(prove)
