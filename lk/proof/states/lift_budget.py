"""One untruncated word update fits the polynomial code bound. Section deletion is reduction."""
from fingerprints import *


def budget(N, Y, z):
    return LE(mul(suc(z), rep(Y, 16)), N)


def lift_size(Q, C):
    return mul(mul(C, Q), rep(Q, 16))


def prove():
    q, Q, C, x, Y, z, y, c, u = vv(2817, 9)
    Z, O = W.Z, W.O
    N = lift_size(Q, C)
    M = mul(C, Y)
    K = rep(q, 16)
    L = rep(Q, 16)
    pq, pQ, pc = map(hyp, [LT(Z, q), LT(Z, Q), LT(Z, C)])
    low = right(pa(12, L, mul(C, Q)), D.factor(lt_le(pQ, grow_le(pQ, 16)), mul(C, Q)))
    lx = hyp(LT(x, mul(C, Q)))
    first = left(pa(12, L, suc(x)), right(pa(12, L, mul(C, Q)), P.scale(L, D.discard(x, mul(C, Q), lx))))
    init = intro_all([(x, mul(C, Q))], pair(lt_le(lx, low), first))
    py = hyp(LT(Z, Y))
    bound = hyp(budget(N, mul(q, Y), z))
    small = hyp(LT(y, mul(K, suc(z))))
    d = rep(Y, 16)
    pd = lt_le(py, grow_le(py, 16))
    eq0 = grow_product(q, Y, 16, None)
    match = combine(pa(11, K, suc(z), d), flip(pa(11, K, suc(z), d)), lift(pa(12, K, suc(z)), lambda t: mul(t, d)),
                  pa(11, suc(z), K, d), lift(flip(eq0), lambda t: mul(suc(z), t)))
    cost = D.times_r(D.discard(y, mul(K, suc(z)), small), pd)
    next0 = le_le(right(match, cost), bound)
    high = le_le(right(pa(12, d, suc(y)), D.factor(pd, suc(y))), next0)
    step = gens([Y, z, y], intros([py.f, bound.f, small.f], pair(lt_le(at(D.gt, y), high), next0)))
    eq, _, _ = setup_normal()
    value = ap(M, c, u)
    given = hyp(residue(mul(C, mul(q, Y)), z, value))
    pm = D.L(pa(9, C), D.mul_l(pc, py))
    r = V(2826)

    def take(lr, hit):
        k = ap(q, r, c)
        e = trans(hit, eq(ap(mul(C, mul(q, Y)), r, value), ap(M, k, u)))
        le = right(flip(e), le_le(D.factor(pm, k), D.in_sum(mul(M, k), u)))
        return give(residue(M, z, u), k, D.bounded_succ(le), e)
    drop = gens([Y, z, c, u], intros([py.f, given.f], get(given, r, take)))
    return gens([q, Q, C], intros([pq.f, pQ.f, pc.f], pack(init, step, drop)))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
