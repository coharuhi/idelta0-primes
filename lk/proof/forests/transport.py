"""Transfer a short sum and its single-valuedness across bounded pointwise equivalence."""
from forest import *
import forest as F


def prove():
    n, A, cap, limit, guard = F.n, F.A, F.cap, F.limit, F.guard
    j, x, v, w = vv(3402, 4)
    p = V(1354)
    f, g = S.array(187, []), S.array(188, [])
    test = AND(*S.single(f))
    equiv = every([(j, n), (x, cap)], [], AND(IF(f(j, x), g(j, x)), IF(g(j, x), f(j, x))))
    same = hyp(equiv)
    have, one = split(hyp(test))
    lj = hyp(LT(j, n))

    def eff(t, l):
        return many(same, (j, lj), (t, l))

    def witness(lx, data):
        return give(Bex(x, cap, g(j, x)), x, lx, use(proj(eff(x, lx), 0), data))
    provide = intro_all([(j, n)], get(inst(have, j, lj), x, witness))
    lv, lw = hyp(LT(v, cap)), hyp(LT(w, cap))

    def before(t, l):
        return use(proj(eff(t, l), 1), hyp(g(j, t)))
    equal = apply(many(one, (j, lj), (v, lv), (w, lw)), before(v, lv), before(w, lw))
    unique = intro_all([(j, n), (v, cap), (w, cap)], intros([g(j, v), g(j, w)], equal))
    fs, gs = CL.rowfacts(f, have, one), CL.rowfacts(g, provide, unique)
    w = V(1356)

    def val(t, a, k):
        return S.scan(t, a, k)

    def inv(t):
        return IF(LE(t, n), every([(v, limit), (w, limit)], [val(g, t, v), val(f, t, w)], EQ(v, w)))

    def wrap(t, proof):
        return intro(LE(t, n), intro_all([(v, limit), (w, limit)], intros([val(g, t, v), val(f, t, w)], proof)))
    lv, lw = hyp(LT(v, limit)), hyp(LT(w, limit))
    zero = lambda col, t, a, l: use(inst(col[4], a, l), hyp(val(t, W.Z, a)))
    init = wrap(W.Z, trans(zero(gs, g, v, lv), flip(zero(fs, f, w, lw))))
    more = hyp(LE(suc(j), n))
    small = lt_le(at(D.gt, j), more)
    old = use(hyp(inv(j)), weak_lt(small))
    r = V(1355)

    def advance(lp, hp, lr, hr, lx, item):
        prev = apply(many(old, (p, lp), (r, lr)), hp, hr)
        action = use(proj(many(same, (j, small), (x, lx)), 0), item)
        new = apply(many(gs[5], (j, small), (v, lv), (p, lp), (x, lx)), hyp(val(g, suc(j), v)), hp, action)
        recent = apply(many(fs[5], (j, small), (w, lw), (r, lr), (x, lx)), hyp(val(f, suc(j), w)), hr, item)
        return combine(new, lift(prev, lambda a: add(a, x)), flip(recent))
    step = get(at(gs[2], j), p, lambda *ar: get(at(fs[2], j), r, lambda *br: get(inst(have, j, small), x, lambda *cr: advance(*ar, *br, *cr))))
    end = use(at(induction(j, inv(j), init, wrap(suc(j), step)), n), pa(15, n))

    def actual(lw, hit):
        eq = apply(many(end, (v, lv), (w, lw)), hyp(val(g, n, v)), hit)
        return rw(flip(eq), lambda t: val(f, n, t), hit)
    result = intro_all([(v, limit)], intro(val(g, n, v), get(at(fs[2], n), w, actual)))
    return gens([*AC.frm, n, A], intros([*guard, test, equiv], pair(pair(provide, unique), result)))


if __name__ == '__main__':
    setup_forest(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
