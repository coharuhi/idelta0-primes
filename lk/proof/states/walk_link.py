"""One symbol, appended at the low end, consumes a factor 256 of height allowance."""
from walk_function import *
from word_average import num
import polynomial as POLY


def joinstage(K, P):
    a, w, l, s, t, h = vv(2917, 6)
    B = num(16)
    return every([(a, K), (w, P), (l, B), (s, K), (t, K), (h, K)],
            [stage0(P, a, w, s, t), stage0(B, a, l, t, h)], stage0(mul(B, P), a, ap(B, w, l), s, h))


def prove():
    K, N, M, P0, w, l, u, v, y, r, t, i, s, h, f, k = vv(2923, 16)
    Z, O = W.Z, W.O
    B = num(16)
    before = outcome(K, N, M, P0, w, v, u)
    letter = outcome(K, N, M, B, l, y, v)
    hs = [laws1(K, N)[0], joinstage(K, P0)]
    obs, join = map(hyp, hs)
    idx = [(w, P0), (l, B), (u, M), (v, M), (y, M)]
    lw, ll, lu, lv, ly = [p for _, p in slots0(idx)]
    new = mul(B, P0)
    word = ap(B, w, l)
    eq, adj, _ = setup_normal([B])
    z = V(2880)
    bnd = mul(square(P0), suc(z))
    cap = mul(square(new), suc(z))
    fitting = hyp(LE(cap, N))
    seed = hyp(residue(M, z, u))
    lz = hyp(LT(z, N))
    # (16 P)^2(z+1)=16^2(P^2(z+1)).
    charge = eq(mul(square(B), bnd), cap)
    pb = at(D.zgt, num(15))
    positive = lt_le(pb, D.factor(pb, B))
    first = le_le(right(charge, D.factor(positive, bnd)), fitting)
    current = apply(inst(hyp(before), z, lz), first, seed)

    def extend(lr, old):
        rem0, old0 = split(old)
        sr = lt_le(lr, first)
        step = right(charge, POLY.scale(square(B), D.discard(r, bnd, lr)))
        selected = apply(inst(hyp(letter), r, sr), le_le(step, fitting), rem0)

        def final(lt, updated):
            rem1, new0 = split(updated)
            a, b, c = vv(2796, 3)
            la = hyp(LT(a, K))

            def move(ls, lh, one, lf, lk, two):
                ox, mx, view = split(one, 3)
                oy, my, other = split(two, 3)
                e = apply(many(obs, (a, la), (r, sr), (h, lh), (f, lf)), view, oy)
                typed = rw(flip(e), lambda i: stage0(B, a, l, i, k), my)
                match = apply(many(join, (a, la), (w, lw), (l, ll), (s, ls), (h, lh), (k, lk)), mx, typed)
                dest = Bex(b, K, Bex(c, K, conj(probe(a, z, b), stage0(new, a, word, b, c), probe(a, t, c))))
                return intro_exists(dest, [(s, ls), (k, lk)], pack(ox, match, other))
            result = wrap_ex(inst(old0, a, la), [s, h], lambda *ar: wrap_ex(inst(new0, a, la), [f, k], lambda *bs: move(*ar, *bs)))
            goal = Bex(V(2881), cap, AND(residue(M, V(2881), y),
                         tracks(K, z, word, V(2881), probe, lambda a, l, s, t: stage0(new, a, l, s, t))))
            return give(goal, t, lt_le(lt, step), pair(rem1, intro_all([(a, K)], result)))
        return get(selected, t, final)
    value = intro_all([(z, N)], intros([fitting.f, seed.f], get(current, r, extend)))
    assert value.f == outcome(K, N, M, new, word, y, u)
    forward = intro_all(idx, intros([before, letter], value))
    # Zero symbols consume nothing.
    avail, unit = map(hyp, [separates(K, N)[0], identity0(K)])
    a, b, c = vv(2796, 3)
    la = hyp(LT(a, K))

    def initial(ls, info):
        mark = many(unit, (a, la), (s, ls))
        dest = Bex(b, K, Bex(c, K, conj(probe(a, z, b), stage0(O, a, Z, b, c), probe(a, z, c))))
        return intro_exists(dest, [(s, ls), (s, ls)], pack(info, mark, info))
    data = intro_all([(a, K)], get(many(avail, (a, la), (z, lz)), s, initial))
    size = mul(square(O), suc(z))
    goal = Bex(V(2881), size, AND(residue(M, V(2881), u), tracks(K, z, Z, V(2881), probe, lambda a, l, s, t: stage0(O, a, l, s, t))))
    hit = give(goal, z, H(eq(suc(z), size), at(D.gt, z)), pair(seed, data))
    base = intro_all([(u, M), (z, N)], intros([LE(size, N), seed.f], hit))
    assert base.f == Ball(u, M, outcome(K, N, M, O, Z, u, u))
    return gens([K, N, M], pair(intros([avail.f, unit.f], base), gen(P0, intros(hs, forward))))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
