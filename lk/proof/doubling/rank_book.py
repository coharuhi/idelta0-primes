"""The interval rank table and the numerical witnesses on the original outer hypotheses."""
from install_factory import *
from top_indices import outer_hs
from top_numbering import power_dy
from height import base_laws
from edge_price import positive_mul
from raised import grow_le


def precision_scale(q):
    return mul(power(q, 10), power(q, 54))


def fee(q):
    u = mul(q, rep(q, 3))
    return mul(mul(q, mul(u, u)), twice(W.O))


def rate(q):
    d = power(q, 54)
    return [LT(d, suc(rep(q, 18))), LT(W.Z, d), LT(twice(W.O), suc(d)), LE(fee(q), d),
            EQ(rep(q, 6), precision_scale(q))]


def pay(q, low, dq):
    pq = proj(dq, 0)
    d = power(q, 54)
    _, adj, derive = setup_normal([q])
    two = derive(twice(W.O), q, low, pa(5, num(10)))

    @cache
    def pos(k):
        if k == 1:
            return pq
        h = pos(k // 2)
        sq = positive_mul(h, h)
        return positive_mul(pq, sq) if k % 2 else sq

    def up0(k, l):
        return adj(D.factor(pos(l - k), power(q, k)), power(q, k), power(q, l))
    d64 = adj(up0(54, 64), d, rep(q, 6))
    high = le_le(d64, grow_le(pos(64), 12))
    lower = le_le(two, up0(1, 54))
    price = le_le(adj(P.scale(power(q, 19), two), fee(q), power(q, 20)), up0(20, 54))
    equality = setup_normal([q])[0](rep(q, 6), precision_scale(q))
    result = pack(under(high), pos(54), under(lower), price, equality)
    distinguish(result.f, conj(*rate(q)))
    return result


def prove():
    h, b, m, J, Q = fs = vv(321, 5)
    q = radix(up(h))
    pres = suc(up(h))
    hs = outer_hs(*fs)
    old, miss, *data = map(hyp, hs)
    lq, end = data[-2:]
    low, dq = data[6:8]
    a = V(3899)

    def read(_, p):
        lt0, e, _, tag0 = split(p, 4)
        match = cancel_left(combine(pa(3, W.O, a), flip(e), pa(3, pres, W.O)), a, pres)
        return pair(H(match, lt0), rw(match, lambda i: rank(q, i, J, Q), tag0))
    short, rank0 = split(get(end, a, read))
    zero = proj(law(previous('no_wrap'), b, h, dq, miss), 0)
    t = V(1145)
    zeroQ = intro_all([(t, suc(Q))], inst(zero, t, lt_le(hyp(LT(t, suc(Q))), D.add_r(lq, W.O))))
    book = law(previous('rank_table'), q, pres, J, Q, short, refl(q), dq, rank0, zeroQ)
    return gens(fs, intros(hs, pack(rank0, book, pay(q, low, dq))))


if __name__ == '__main__':
    run(prove)
