"""Pay the projection inequalities, including the unit reserved before integer division."""
from joint_shift import *
from height import floor_size


def small_section(q, b, T):
    return LE(mul(floor_size(q), b), add(T, twice(power(q, 54))))


def enough_marginal(q, w, b, v):
    C, K, d = floor_size(q), mul(w, w), power(q, 54)
    return LE(mul(K, mul(C, b)), add(mul(C, v), mul(K, d)))


def enough_joint(q, w, v, T):
    C, K, d = floor_size(q), mul(w, w), power(q, 54)
    B = mul(C, rep(q, 6))
    t = add(T, twice(d))
    return LE(add(mul(B, mul(C, v)), mul(B, K)), mul(K, add(mul(t, t), mul(B, d))))


def prove():
    q, w, b, d, v, T = vs = vv(1160, 6)
    B = Bill(q, W.Z, w)
    C = floor_size(q)
    K, S = B.K, mul(C, B.s)
    low = hyp(LE(num(12), q))
    pq = positive_q(q, low)
    norm, adj, derive = setup_normal()

    def positive(k):
        if k == 1:
            return pq
        half = positive(k // 2)
        sq = positive_mul(half, half)
        return positive_mul(pq, sq) if k % 2 else sq

    def climb(k, t):
        return adj(D.factor(positive(t - k), power(q, k)), power(q, k), power(q, t))
    # C*s = q^78 and q^30 d = q^84.
    margin = hyp(affine_near(B, b, v))
    x, y = terms(enough_marginal(q, w, b, v))
    first = derive(mul(B.P, x), mul(B.P, y), P.scale(C, proj(margin, 0)), P.scale(K, climb(78, 84)))
    # q^156 + q^108 <= 2 q^156 <= q^162.
    result = hyp(joint_near(B, b, d, v))
    l, r = hyp(small_section(q, b, T)), hyp(small_section(q, d, T))
    coeff = derive(twice(W.O), q, low, pa(5, num(10)))
    two = le_le(coeff, climb(1, 6))
    reserve = derive(add(power(q, 156), power(q, 108)), power(q, 162),
                   climb(108, 156), P.scale(power(q, 156), two))
    x, y = terms(enough_joint(q, w, v, T))
    adjusted = derive(mul(B.P, x), mul(B.P, y), P.scale(mul(C, C), result), P.scale(K, reserve), P.scale(mul(B.P, K), prod_bound(l, r)))
    pos = positive(30)
    answer = pair(intro(margin.f, cancel_times(pos, first)), intros([result.f, l.f, r.f], cancel_times(pos, adjusted)))
    return gens(vs, intro(low.f, answer))


if __name__ == '__main__':
    run(prove)
