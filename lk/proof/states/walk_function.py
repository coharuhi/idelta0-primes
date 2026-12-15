"""When the code bound fits, a universal walk can yield at most one low representative."""
from universal_walk import *


def stage_unique(K, P):
    a, w, s, t, h = vv(2895, 5)
    return every([(a, K), (w, P), (s, K), (t, K), (h, K)], [stage0(P, a, w, s, t), stage0(P, a, w, s, h)], EQ(t, h))


def identity0(K):
    a, s = vv(2900, 2)
    return every([(a, K), (s, K)], [], stage0(W.O, a, W.Z, s, s))


def prove():
    K, N, M, P, w, u, y, v, r, t, a, s, h, l, k = vv(2902, 15)
    Z, O = W.Z, W.O
    hs = [LT(Z, M), LT(Z, P), LE(mul(square(P), M), N), laws1(K, N)[0], separates(K, N)[1], stage_unique(K, P)]
    pm, pp, room, obs, separate, step = map(hyp, hs)
    idx = [(w, P), (u, M), (y, M), (v, M)]
    lw, lu, ly, lv = [i for _, i in slots0(idx)]

    def val(y):
        return outcome(K, N, M, P, w, y, u)
    cap = mul(square(P), suc(u))
    enough = le_le(POLY.scale(square(P), D.discard(u, M, lu)), room)
    positive = lt_le(pp, D.factor(pp, P))
    low = lt_le(at(D.gt, u), le_le(D.factor(positive, suc(u)), enough))
    eq = flip(combine(lift(pa(9, M), lambda r: add(r, u)), pa(3, Z, u), pa(1, u)))
    rem0 = give(residue(M, u, u), Z, at(D.zgt, u), eq)

    def read(y):
        return apply(inst(hyp(val(y)), u, low), enough, rem0)

    def compare(lr, first, lt, second):
        yr, seen = split(first)
        vt, also = split(second)
        sr, st = lt_le(lr, enough), lt_le(lt, enough)
        a, b = vv(2796, 2)
        la = hyp(LT(a, K))

        def coincide(ls, lh, one, ll, lk, two):
            ox, mx, view = split(one, 3)
            oy, my, other = split(two, 3)
            aligned = apply(many(obs, (a, la), (u, low), (s, ls), (l, ll)), ox, oy)
            move = rw(flip(aligned), lambda i: stage0(P, a, w, i, k), my)
            match = apply(many(step, (a, la), (w, lw), (s, ls), (h, lh), (k, lk)), mx, move)
            goal = Bex(b, K, AND(probe(a, r, b), probe(a, t, b)))
            return give(goal, h, lh, pair(view, rw(flip(match), lambda i: probe(a, t, i), other)))
        equal = wrap_ex(inst(seen, a, la), [s, h], lambda *ar: wrap_ex(inst(also, a, la), [l, k], lambda *bs: coincide(*ar, *bs)))
        same0 = use(many(separate, (r, sr), (t, st)), intro_all([(a, K)], equal))
        aligned = rw(flip(same0), lambda i: residue(M, i, v), vt)
        return same_remainder(M, pm, r, y, v, ly, lv, yr, aligned)
    out = get(read(y), r, lambda *ar: get(read(v), t, lambda *bs: compare(*ar, *bs)))
    uniq = intro_all(idx, intros([val(y), val(v)], out))
    return gens([K, N, M, P], intros(hs, uniq))


if __name__ == '__main__':
    import polynomial as POLY
    sums.init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
