"""Average all subintervals of one seed predicate at a chosen precision."""
from actual import *
import span
from wide_depth import WIDE_DEPTH


def build():
    h, b, u, r, N, c = vs(2290, 6)
    H = span.up(h, WIDE_DEPTH)
    V = suc(H)
    pre = span.frame(h, b, u, r)
    base = list(map(hyp, pre))
    ph = hyp(LT(W.Z, h))
    enough = hyp(LE(N, H))
    low = lt_trans(base[0], D.H(flip(base[1]), at(D.gt, r)))
    square = reuse.copy('square')
    pp = ph
    for _ in range(WIDE_DEPTH):
        low = span.sq_strict(low, pp, proj(base[2], 0))
        pp = span.pos2(pp)
        base = split(apply(at(square, h, b, u, r), *base), 4)
        b, u, r = mul(b, b), mul(u, u), add(mul(b, r), r)
    bound = D.discard(H, b, low)
    room = lt_le(D.mul_lt(low, at(D.zgt, H)), D.times_l(proj(base[2], 0), bound))
    base = split(apply(at(square, h, b, u, r), *base), 4)
    b, u, r = mul(b, b), mul(u, u), add(mul(b, r), r)
    strict = lt_trans(le_lt(use(pa(7, h), ph), base[0]), D.H(flip(base[1]), at(D.gt, r)))
    supplied = [pair(ph, base[0]), pair(base[1], strict), pair(at(D.zgt, H), base[2]),
              pack(base[3], pa(15, H), room), le_lt(use(pa(7, H), pp), at(D.gt, H)),
              enough, le_lt(left(flip(pa(10, N)), enough), at(D.gt, H))]
    src = at(reuse.copy('seedtree'), h, b, H, V, u, r, N, c)
    body = apply(src, *supplied)
    return gens(vs(2290, 6), intros([*pre, ph.f, enough.f], body))


if __name__ == '__main__':
    span.start(sys.argv[1])
    W.finish(build())
