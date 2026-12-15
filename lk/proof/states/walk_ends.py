"""At the beginning padding leaves just membership. At the end it leaves the exact hit formula."""
from walk_counts import *


def prove():
    K, N, M, D0, y, j, r, u = vv(2626, 8)
    Z, O = W.Z, W.O
    n = rep(D0, 2)
    hs = [*walk_conditions(K, N, M, D0), smooth.dy(D0)]
    *ground, dy = map(hyp, hs)
    pn = lt_le(proj(dy, 0), grow_le(proj(dy, 0), 2))
    empty = use(proj(apply(at(reuse.copy('walk_recurrence'), K, N, M, D0), *ground), 0), pn)
    ly, lj = hyp(LT(y, M)), hyp(LT(j, n))

    def slot(k):
        return padded(K, N, M, k, j, y)

    def hit(k, r):
        return hit0(K, N, M, k, r, y)

    def begin():
        rem0 = give(residue(O, j, Z), j, at(D.gt, j), flip(trans(pa(1, mul(O, j)), smooth.one_l(j))))

        def check(lr, info):
            res, marked = split(info)
            e = same_remainder(O, pa(6), j, r, Z, lr, pa(6), res, rem0)

            def read(lu, body):
                mem, seen = split(body)
                actual = rw(e, lambda k: outcome(K, N, M, O, k, y, u), seen)
                value = use(proj(many(empty, (u, lu), (y, ly)), 0), actual)
                return rw(flip(value), member, mem)
            return get(marked, u, read)
        forward = intro(slot(O), get(hyp(slot(O)), r, check))
        unit = use(proj(many(empty, (y, ly), (y, ly)), 1), refl(y))
        flag = give(hit(O, Z), y, ly, pair(hyp(member(y)), unit))
        back = intro(member(y), give(slot(O), Z, pa(6), pair(rem0, flag)))
        return pair(forward, back)

    def end():
        mark = hit(n, j)
        e = flip(combine(lift(pa(9, n), lambda i: add(i, j)), pa(3, Z, j), pa(1, j)))
        rem0 = give(residue(n, j, j), Z, at(D.zgt, j), e)

        def read(lr, info):
            res, flag = split(info)
            match = same_remainder(n, pn, j, r, j, lr, lj, res, rem0)
            return rw(match, lambda k: hit(n, k), flag)
        return pair(intro(slot(n), get(hyp(slot(n)), r, read)), intro(mark, give(slot(n), j, lj, pair(rem0, hyp(mark)))))
    return gens([K, N, M, D0], intros(hs, intro_all([(y, M), (j, n)], pair(begin(), end()))))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
