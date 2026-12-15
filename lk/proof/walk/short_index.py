"""Read a binary index from a synchronized clock, using just the residue of its rank."""
from radix_gap import *
from lettertape import frame, place


def local_index(K, n, T, e, j):
    x = V(2111)
    return Bex(x, suc(T), AND(place(K, e, x), rank(K, n, j, x)))


def prove(gap0, ranks):
    K, n, D0, T, e, j, k, x, y = vv(2112, 9)
    O, Z = W.O, W.Z
    hs = [EQ(K, suc(n)), LE(D0, n), *frame(K, D0, T)]
    bn, fit, large, dk, dd, first, total, unique, grow = map(hyp, hs)
    pn = lt_le(proj(dd, 0), fit)
    start, step = split(law(ranks, K, n, pn, bn, dk))

    def loc(e, j):
        return local_index(K, n, T, e, j)

    def at1(lx, f):
        t = law(unique, O, x, O, f, first)
        return give(loc(O, Z), O, L(t, lx), pair(first, start))
    unit = get(law(total, O, under(use(pa(7, D0), proj(dd, 0))), Y.dy_one()), x, at1)
    le, de, p = map(hyp, [LT(e, D0), dy(e), loc(e, j)])

    def succ0(lx, data):
        clock, code = split(data)
        bound, new = split(law(grow, e, x, le, de, clock))
        return give(loc(twice(e), suc(j)), mul(K, x), under(bound), pair(new, law(step, j, x, code)))
    move = gens([e, j], intros([le.f, de.f, p.f], get(p, x, succ0)))
    lj, lk, q = map(hyp, [LT(j, n), LT(k, n), loc(e, k)])

    def compare(_, a, __, b):
        u, v = split(a)
        r, s = split(b)
        return law(proj(law(gap0, K, n, pn, bn, j, k, x, y, v, s), 0), law(unique, e, x, y, u, r), lj, lk)
    single = gens([e, j, k], intros([lj.f, lk.f, p.f, q.f], get(p, x, lambda *ar: get(q, y, lambda *bs: compare(*ar, *bs)))))

    def claim(e):
        return IF(LE(e, D0), Bex(j, e, loc(e, j)))
    initial = intro(LE(O, D0), give(Bex(j, O, loc(O, j)), Z, pa(6), unit))

    def double(e, de, ih):
        le = hyp(LE(twice(e), D0))
        below = lt_le(add_pos_left(e, proj(de, 0)), le)

        def advance(lj, old):
            bound = lt_le(add_lt(lj, O), D.plus_l(e, use(pa(7, e), proj(de, 0))))
            return give(Bex(j, twice(e), loc(twice(e), j)), suc(j), bound, law(move, e, j, below, de, old))
        return intro(le.f, get(use(ih, weak_lt(below)), j, advance))
    height = law(dyadic(e, claim, initial, double), D0, dd, pa(15, D0))
    return gens([K, n, D0, T], intros(hs, pack(unit, move, single, height)))


if __name__ == '__main__':
    certify(prove)
