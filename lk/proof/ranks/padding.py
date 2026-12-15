"""Uniform padding of the hole interval, without a last incomplete child."""
from affine import *


def prove():
    b, q, Q, k, j, r = vv(910, 6)
    two = twice(W.O)
    square = mul(q, q)
    hs = [LE(two, q), LT(W.Z, Q), LT(b, mul(Q, twice(q)))]
    large, pos, lt = map(hyp, hs)
    _, _, derive = setup_normal()
    goal = Bex(r, suc(square), conj(LT(W.Z, r), LE(b, mul(Q, r)), LE(mul(Q, r), add(b, Q))))

    def calc(_, lj, raw):
        low, hi = D.under(Q, b, pos, k, j, lj, raw)
        bad = hyp(LE(twice(q), k))
        false = lt_le(lt, le_le(D.times_l(pos, bad), low))
        small = prove_by_contra(bad.f, false, pa(15, b))
        cap = derive(suc(k), square, D.discard(k, twice(q), small), P.scale(q, large))
        bound0 = derive(mul(Q, suc(k)), add(b, Q), low)
        return give(goal, suc(k), D.bounded_succ(cap), pack(at(D.zgt, k), weak_lt(hi), bound0))
    claim = wrap_ex(at(use(at(D.div, Q), pos), b), [k, j], calc)
    return gens([b, q, Q], intros(hs, claim))


if __name__ == '__main__':
    init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
