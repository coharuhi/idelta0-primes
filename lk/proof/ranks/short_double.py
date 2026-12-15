"""Relational doubling whenever the pigeon domain is short in a supplied summation frame."""
from interval_bound import *
import interval_bound as IB
from distributions import count_all


def prove():
    b, Z, O = IB.b, W.Z, W.O
    n = twice(b)
    pos = hyp(LT(Z, b))
    total = hyp(IB.totality)
    i, j = vv(471, 2)
    y, v, x, t = V(503), V(504), V(505), V(514)
    pair0 = lambda y, x: R(x, y)
    l0, l1, ly = hyp(LT(i, n)), hyp(LT(j, n)), hyp(LT(y, b))
    bad = intro_exists(IB.collision, [(i, l0), (j, l1), (y, ly)], pack(hyp(R(i, y)), hyp(R(j, y)), hyp(-EQ(i, j))))
    same = prove_by_contra(-EQ(i, j), bad, hyp(-IB.collision))
    unique = intro_all([(i, n), (j, n)], intros([R(i, y), R(j, y)], same))
    subset = facts(n, lambda x: pair0(y, x))
    rule = use(subset[3], unique)
    cap = intro_all([(y, b)], intro(full(y), intro_all([(v, bound(n))], inst(rule, v, hyp(LT(v, bound(n)))))))

    def hit(ly, raw):
        return give(Bex(t, b, AND(full(t), R(x, t))), y, ly, pair(refl(y), raw))
    cover = intro_all([(x, n)], intro(full(x), get(inst(total, x, hyp(LT(x, n))), y, hit)))
    src, dst, le = split(apply(apply_bound(n, b, O, full, full, pair0), cap, cover), 3)
    alln, allb = count_all(n), count_all(b)
    a, c = vv(985, 2)

    def compare(la, ha, lc, hc):
        nd = use(inst(alln, a, la), ha)
        bd = use(inst(allb, c, lc), hc)
        size = apply(many(le, (a, la), (c, lc)), ha, hc)
        fail = IB.derive(n, b, same_le(flip(nd)), size, same_le(bd))
        return fail
    claim = get(src, a, lambda *ar: get(dst, c, lambda *bs: compare(*ar, *bs)))
    sm = le_le(D.in_sum(b, b), hyp(LE(n, AC.high)))
    claim = prove_by_contra(-IB.collision, L(pa(1, b), D.add_l(b, pos)), cut(sm, claim))
    return gens([b, *AC.frm], intros([pos.f, *frame0([n]), total.f], claim))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
