"""Small ranks make a finite power table. A separate bounded induction goes from the last index to zero."""
from radix_cut import *


def subleft(x, y):
    return right(pa(3, y, x), D.in_sum(y, x))


def offset(j, i):
    return combine(pa(2, j, W.O, i), lift(pa(3, W.O, i), lambda a: add(j, a)))


def backwards(J, j, i, f, start, down):
    # down is a bounded universal theorem on j<J.  Induct on the distance i from J.
    def inv(i):
        return every([(j, suc(J))], [EQ(add(j, i), J)], f(j))

    def wrap(i, proof):
        return intro_all([(j, suc(J))], intro(EQ(add(j, i), J), proof))
    e0 = trans(flip(pa(1, j)), hyp(EQ(add(j, W.Z), J)))
    base = wrap(W.Z, rw(flip(e0), f, start))
    e = trans(offset(j, i), hyp(EQ(add(j, suc(i)), J)))
    ls = right(e, D.in_sum(suc(j), i))
    lt = lt_le(at(D.gt, j), ls)
    past = use(inst(hyp(inv(i)), suc(j), D.bounded_succ(ls)), e)
    step = wrap(suc(i), use(inst(down, j, lt), past))
    all0 = induction(i, inv(i), base, step)

    def finish(u, eq):
        return use(inst(at(all0, u), j, hyp(LT(j, suc(J)))), eq)
    return intro_all([(j, suc(J))], smooth.gap_le(j, J, V(4019), D.from_succ(j, J, hyp(LT(j, suc(J)))), finish))


def prove():
    q, m, J, Q, j, i, x, y, u, v = vv(4009, 10)
    Z, O = W.Z, W.O
    hs = base_laws(q, m, J, Q)
    lj, base, dy, top, zero = map(hyp, hs)
    prev = apply(at(reuse.copy('rank_step'), J, q, m), lj, base, dy)

    def f(j, x):
        return rank(q, m, j, x)

    def exists(j):
        return Bex(x, suc(Q), f(j, x))

    def child(j, x, lt, h):
        return apply(at(prev, j, x), le_lt(D.discard(j, J, lt), lj), h)
    lt = hyp(LT(j, J))

    def lower(lx, rx):
        def give0(lu, info):
            return give(exists(j), u, lt_trans(lu, lx), proj(info, 1))
        return get(child(j, x, lt, rx), u, give0)
    down = intro_all([(j, J)], intro(exists(suc(j)), get(hyp(exists(suc(j))), x, lower)))
    av = backwards(J, j, i, exists, give(exists(J), Q, at(D.gt, Q), top), down)

    def one(j):
        return every([(x, suc(Q)), (y, suc(Q))], [f(j, x), f(j, y)], EQ(x, y))

    def inv(j):
        return IF(LE(j, J), one(j))

    def wrap(j, proof):
        return intro(LE(j, J), intro_all([(x, suc(Q)), (y, suc(Q))], intros([f(j, x), f(j, y)], proof)))
    lx, ly = map(hyp, [LT(x, suc(Q)), LT(y, suc(Q))])

    def at0(x, l):
        return use(inst(zero, x, l), hyp(f(Z, x)))
    start = wrap(Z, trans(at0(x, lx), flip(at0(y, ly))))
    short = hyp(LE(suc(j), J))
    past = use(hyp(inv(j)), weak_lt(lt_le(at(D.gt, j), short)))

    def shrink(x):
        return child(j, x, lt_le(at(D.gt, j), short), hyp(f(suc(j), x)))

    def join(lu, first, lv, second):
        hu, ru = split(first)
        hv, rv = split(second)
        a = apply(many(past, (u, lt_trans(lu, lx)), (v, lt_trans(lv, ly))), ru, rv)
        return combine(flip(hu), lift(a, lambda t: mul(q, t)), hv)
    step = wrap(suc(j), get(shrink(x), u, lambda *xs: get(shrink(y), v, lambda *ys: join(*xs, *ys))))
    unique = induction(j, inv(j), start, step)
    solo = intro_all([(j, suc(J))], use(at(unique, j), D.from_succ(j, J, hyp(LT(j, suc(J))))))
    # Compare q*x with any successor obtained by descending from Q.
    rx = hyp(f(j, x))
    old = inst(solo, j, lt_trans(lt, at(D.gt, J)))

    def take(ly, ry):
        def use0(lu, info):
            eu, ru = split(info)
            h = apply(many(old, (x, lx), (u, lt_trans(lu, ly))), rx, ru)
            target = trans(lift(h, lambda t: mul(q, t)), eu)
            return pair(left(flip(target), D.from_succ(y, Q, ly)), rw(flip(target), lambda a: f(suc(j), a), ry))
        return get(child(j, y, lt, ry), u, use0)
    grow = get(inst(av, suc(j), add_lt(lt, O)), y, take)
    step0 = intro_all([(j, J), (x, suc(Q))], intro(rx.f, grow))

    def base0(lx, r):
        return rw(use(inst(zero, x, lx), r), lambda t: f(Z, t), r)
    unit = get(inst(av, Z, at(D.zgt, J)), x, base0)
    return gens([q, m, J, Q], intros(hs, pack(unit, av, solo, step0)))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
