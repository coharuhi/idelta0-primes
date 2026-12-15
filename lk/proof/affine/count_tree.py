"""A forest of short length gives a count tree. Verify the actual count at each leaf."""
from forest_union import *
import counts as CT, forest_union as FU


def init0(path):
    prepare0(path)
    for name in 'Z O N A g t k v w x y u r l a h b z T c G eq adj derive frm guard cap n amount limit'.split():
        globals()[name] = getattr(FU, name)


def prove():
    data = hyp(all_laws())
    main = apply(at(reuse.copy('forest'), *frm, n, N, A, g), *map(hyp, guard), data)
    tested, avail, unique, step, _ = split(main, 5)
    lk = hyp(LT(k, N))
    dt = smooth.dy_one()
    fits = left(flip(smooth.one_l(suc(k))), D.discard(k, N, lk))
    lt = D.bounded_succ(use(pa(7, N), le_lt(pa(5, k), lk)))
    ok, one = split(at_node(tested, O, lt, k, lk, dt, fits))
    table = row(O, k)
    have, single, zero, next0 = S.prefix(table, list(map(hyp, guard)), ok, one)

    def value(j, v):
        return S.scan(table, j, v)

    def mark(a):
        return hit(a, k)
    col = CT.Count(n, mark)
    S.q, S.c, S.room = n, A, amount
    j, p, x0 = vv(1580, 3)

    def inv(j):
        return IF(LE(j, n), every([(v, limit), (u, col.bound)], [value(j, v), col.val(j, u)], EQ(v, mul(A, u))))

    def wrap(j, proof):
        return intro(LE(j, n), intro_all([(v, limit), (u, col.bound)], intros([value(j, v), col.val(j, u)], proof)))
    lv = hyp(LT(v, limit))
    vz = use(inst(zero, v, lv), hyp(value(Z, v)))
    init = wrap(Z, combine(vz, flip(pa(9, A)), lift(flip(col.initial(u)), lambda a: mul(A, a))))
    more = hyp(LE(suc(j), n))
    lj = lt_le(at(D.gt, j), more)
    old = use(hyp(inv(j)), weak_lt(lj))
    law = split(inst(data, j, lj), 4)[-1]

    def advance(lw, hw, lp, hp, lx, item):
        prev = apply(many(old, (w, lw), (p, lp)), hw, hp)
        update = apply(many(next0, (j, lj), (v, lv), (w, lw), (x0, lx)), hyp(value(suc(j), v)), hw, item)
        leaf = use(many(law, (k, lk), (x0, lx)), item)

        def test(flag):
            bit = O if flag.f == mark(j) else Z
            val = use(proj(leaf, 0 if bit == O else 1), flag)
            plus = col.step(j, lj, u, p, lp, flag)
            term = combine(update, lift(prev, lambda a: add(a, x0)), lift(val, lambda a: add(mul(A, p), a)),
                eq(add(mul(A, p), A if bit == O else Z), mul(A, add(p, bit))), lift(flip(plus), lambda a: mul(A, a)))
            return cut(hp, term)
        return by_cases(mark(j), test, test)
    gather = get(at(have, j), w, lambda *xs: get(at(col.exists, j), p, lambda *ys: get(inst(ok, j, lj), x0, lambda *zs: advance(*xs, *ys, *zs))))
    end = use(at(induction(j, inv(j), init, wrap(suc(j), gather)), n), pa(15, n))
    dest = Bex(u, col.bound, AND(col.val(n, u), EQ(v, mul(A, u))))

    def finish(lu, hit):
        same = apply(many(end, (v, lv), (u, lu)), hyp(value(n, v)), hit)
        return give(dest, u, lu, pair(hit, same))
    out = intro_all([(k, N), (v, limit)], intro(value(n, v), get(at(col.exists, n), u, finish)))
    return gens([*frm, n, N, A, g], intros([*guard, CT.guards[-1], data.f], pair(pack(avail, unique, step), out)))


if __name__ == '__main__':
    init0(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
