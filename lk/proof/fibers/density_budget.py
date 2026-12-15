"""Pay the extra factor q in the off-diagonal term, with all denominators cleared."""
from affine import *


def prove():
    A, D0, q, t, delta, s, z, e, m = vs = vv(675, 9)

    def num(x):
        a = W.Z
        for _ in range(x):
            a = suc(a)
        return a
    _, _, derive = setup_normal()

    def sq(x):
        return mul(x, x)
    D2 = sq(D0)
    q3 = mul(q, sq(q))
    q4 = mul(q, q3)
    hs = [LT(W.Z, A), LE(num(2), D0), LE(num(12), q), LE(mul(D0, t), mul(num(2), A)),
        LE(mul(D2, delta), A), LE(s, add(t, mul(num(2), delta))), LE(mul(A, z), add(sq(s), mul(A, delta))),
        LE(mul(D2, e), mul(q3, A)), LE(mul(q, m), add(add(add(t, mul(q, delta)), mul(q3, z)), e))]
    pos, large, amount, cap, small, sec, cross, err, union = map(hyp, hs)
    slack = derive(mul(mul(num(2), D0), delta), A, P.scale(mul(D0, delta), large), small)
    section = derive(mul(D0, s), mul(num(3), A), P.scale(D0, sec), cap, slack)
    squared = derive(mul(D2, sq(s)), mul(num(9), sq(A)), P.scale(mul(D0, s), section), P.scale(mul(num(3), A), section))
    lhs = mul(D2, z)
    rhs = mul(num(10), A)
    combined = derive(mul(A, lhs), mul(A, rhs), P.scale(D2, cross), squared, P.scale(A, small))
    pair0 = cancel_times(pos, combined)
    enough = derive(W.O, q, pa(5, num(11)), amount)
    covered = derive(mul(q, A), mul(q3, A), P.scale(mul(q, A), enough), P.scale(mul(sq(q), A), enough))
    final = derive(mul(D2, mul(q, m)), add(mul(D2, t), mul(q4, A)), P.scale(D2, union),
              P.scale(q, small), P.scale(q3, pair0), err, covered, P.scale(mul(q3, A), amount))
    return gens(vs, intros(hs, pack(section, pair0, final)))


if __name__ == '__main__':
    init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
