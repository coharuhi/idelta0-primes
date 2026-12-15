"""Raise the radix of an available rank by twenty squarings. The new witness is bounded by the same power of the old one."""
from stopping import *


def grow_dy(prod, dy, k):
    for _ in range(k):
        dy = mult(prod, dy, dy)
    return dy


def grow_le(pos, k):
    t = D.data(pos)[1]
    result = pa(15, t)
    for _ in range(k):
        wide = D.factor(pos, t)
        result = le_le(result, wide)
        pos = lt_le(pos, wide)
        t = square(t)
    return result


def grow_product(a, b, k, eq):
    pr = refl(mul(a, b))
    for _ in range(k):
        # (ab)(ab)=(aa)(bb) by two applications of associativity and one transposition.
        part = combine(pa(11, a, b, mul(a, b)),
            lift(flip(pa(11, b, a, b)), lambda t: mul(a, t)),
            lift(pa(12, b, a), lambda t: mul(a, mul(t, b))),
            lift(pa(11, a, b, b), lambda t: mul(a, t)), flip(pa(11, a, a, mul(b, b))))
        pr = trans(lift(pr, square), part)
        a, b = square(a), square(b)
    return pr


def growth_le(p, k):
    for _ in range(k):
        b, a = D.data(p)
        p = le_le(right(pa(12, a, b), P.scale(a, p)), P.scale(b, p))
    return p


def prove():
    h, X, j, x, u, y, m, v = vv(1060, 8)
    a = radix(h)
    B = rep(a, 20)
    Z, O = W.Z, W.O
    eq, adj, derive = setup_normal([B])
    hs = [smooth.dy(a), EQ(B, suc(m)), LT(Z, m), smooth.dy(B)]
    dy, base, pm, big = map(hyp, hs)
    start, grow = split(apply(at(reuse.copy('advance_rank'), B, m), pm, base, big))
    prev = apply(at(reuse.copy('rank_step'), h, a, suc(h)), at(D.gt, h), refl(a), dy)

    def target(j, x):
        return Bex(u, suc(rep(x, 20)), rank(B, m, j, u))

    def src(j, x):
        return rank(a, suc(h), j, x)

    def inv(j):
        return IF(LE(j, h), every([(x, suc(X))], [src(j, x)], target(j, x)))
    initial = hyp(src(Z, x))
    pos = proj(proj(initial, 0), 0)
    bound = D.bounded_succ(le_le(use(pa(7, x), pos), grow_le(pos, 20)))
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
            high = trans(flip(grow_product(a, y, 20, eq)), lift(same, lambda t: rep(t, 20)))
            le = right(high, P.scale(B, D.from_succ(v, rep(y, 20), lv)))
            return give(target(suc(j), x), mul(B, v), D.bounded_succ(le), use(at(grow, j, v), rx))
        return get(hit, v, advance)
    nxt = intro(step.f, intro_all([(x, suc(X))], intro(pr.f, get(earlier, y, smaller))))
    result = use(at(induction(j, inv(j), begin, nxt), h), pa(15, h))
    return gens([h, X, m], intros(hs, result))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
