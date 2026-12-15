"""Carry a fixed linear bound through an arbitrary bounded array of short length."""
from affine_counts import *
import affine_counts as AC


def weighted(n, cap, f, a, T):
    S.q, S.c, S.room = n, cap, mul(n, cap)
    j, x, v, w = vv(3402, 4)
    suff = [*AC.guards[:6], LT(mul(AC.high, cap), AC.frm[1]), LE(n, AC.high)]
    point = every([(j, n), (x, suc(cap))], [f(j, x)], LE(mul(a, x), T))
    return suff, S.single(f), point


def weights(n, cap, f, w):
    i, z = vv(3406, 2)
    entry = AND(IF(LT(i, n), AND(LT(z, suc(cap)), f(i, z))), IF(LE(n, i), EQ(z, W.Z)))
    return W.syntax('S', *AC.frm, n, n, w, i, z, entry)


def prove():
    n, cap, a, T = vv(900, 4)
    j, x, v, w = vv(3402, 4)
    f = S.array(170, [])
    guards, tests, point = weighted(n, cap, f, a, T)
    lim = suc(mul(n, cap))
    have, same, first, step = S.prefix(f, list(map(hyp, guards)), *map(hyp, tests))

    def val(i, x):
        return S.scan(f, i, x)

    def inv(i):
        return IF(LE(i, n), every([(v, lim)], [val(i, v)], LE(mul(a, v), mul(i, T))))
    lv = hyp(LT(v, lim))
    zero = use(inst(first, v, lv), hyp(val(W.Z, v)))
    init = AC.derive(mul(a, v), mul(W.Z, T), P.scale(a, same_le(zero)))
    base = intro(LE(W.Z, n), intro_all([(v, lim)], intro(val(W.Z, v), init)))
    next0 = hyp(LE(suc(j), n))
    lj = lt_le(at(D.gt, j), next0)
    old = use(hyp(inv(j)), weak_lt(lj))

    def advance(lw, prev, lx, item):
        prior = use(inst(old, w, lw), prev)
        p = use(many(hyp(point), (j, lj), (x, lx)), item)
        s = apply(many(step, (j, lj), (v, lv), (w, lw), (x, lx)), hyp(val(suc(j), v)), prev, item)
        return AC.derive(mul(a, v), mul(suc(j), T), P.scale(a, same_le(s)), prior, p)
    pr = get(at(have, j), w, lambda *ar: get(inst(hyp(tests[0]), j, lj), x, lambda *bs: advance(*ar, *bs)))
    nxt = intro(next0.f, intro_all([(v, lim)], intro(val(suc(j), v), pr)))
    end = use(at(induction(j, inv(j), base, nxt), n), pa(15, n))
    return gens([*AC.frm, n, cap, a, T], intros([*guards, *tests, point], pair(at(have, n), end)))


def install(n, cap, f, a, T, guard, short, supply, point):
    def edit(t, v):
        tag, args = PN.locate(t)
        if tag == 170 and len(args) == 1:
            return f(args[0], v)
        return R(t, v)
    h = at(expand.copy('subtotals', edit), *AC.frm, n, cap, a, T)
    return split(apply(h, *map(hyp, AC.guards[:6]), guard, short, *split(supply), point))


if __name__ == '__main__':
    setup_state(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
