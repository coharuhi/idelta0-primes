"""Lift a rank witness to a dyadic radix at most the 64th power of the old one."""
from source175 import *
from raised import grow_le, grow_product
from stopping import radix
from domains import rank
import smooth


def prove():
    h, X, j, x, u, y, m, v = vv(1060, 8)
    a = radix(h)
    B = V(1068)
    Z, O = W.Z, W.O
    eq, adj, derive = setup_normal([B])
    hs = [smooth.dy(a), EQ(B, suc(m)), LT(Z, m), smooth.dy(B), LE(B, rep(a, 6))]
    dy, base, pm, big, low = map(hyp, hs)
    start, grow = split(apply(at(reuse.copy('advance_rank'), B, m), pm, base, big))
    prev = apply(at(reuse.copy('rank_step'), h, a, suc(h)), at(D.gt, h), refl(a), dy)

    def target(j, x):
        return Bex(u, suc(rep(x, 6)), rank(B, m, j, u))

    def src(j, x):
        return rank(a, suc(h), j, x)

    def inv(j):
        return IF(LE(j, h), every([(x, suc(X))], [src(j, x)], target(j, x)))
    initial = hyp(src(Z, x))
    pos = proj(proj(initial, 0), 0)
    bound = D.bounded_succ(le_le(use(pa(7, x), pos), grow_le(pos, 6)))
    case0 = give(target(Z, x), O, bound, start)
    begin = intro(LE(Z, h), intro_all([(x, suc(X))], intro(initial.f, case0)))
    step = hyp(LE(suc(j), h))
    lj = lt_le(at(D.gt, j), step)
    old = use(hyp(inv(j)), weak_lt(lj))
    pr = hyp(src(suc(j), x))
    earlier = apply(at(prev, j, x), D.bounded_succ(step), pr)

    def smaller(ly, prior):
        same, rank0 = split(prior)
        hit = use(inst(old, y, lt_trans(ly, hyp(LT(x, suc(X))))), rank0)

        def advance(lv, rx):
            high = trans(flip(grow_product(a, y, 6, eq)), lift(same, lambda t: rep(t, 6)))
            le = right(high, prod_bound(low, D.from_succ(v, rep(y, 6), lv)))
            return give(target(suc(j), x), mul(B, v), D.bounded_succ(le), use(at(grow, j, v), rx))
        return get(hit, v, advance)
    nxt = intro(step.f, intro_all([(x, suc(X))], intro(pr.f, get(earlier, y, smaller))))
    result = use(at(induction(j, inv(j), begin, nxt), h), pa(15, h))
    return gens([h, X, m, B], intros(hs, result))


if __name__ == '__main__':
    run(prove)
