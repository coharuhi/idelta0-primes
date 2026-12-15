"""From evaluation of prescribed words to the three endpoint properties used in the interval argument."""
from adaptive_tape import *


def endpoint0(q, m, Q, J, C, j, p, x, v, F=fixed):
    h = V(2728)
    return Bex(h, rep(Q, 16), AND(entry(q, m, Q, J, C, j, p, h, x, F), F(j, h, x, v)))


def fixed_laws(q, m, Q, J, C, b, F=fixed, E=walk):
    j, Y, h, x, c, u, w, y = vv(2729, 8)
    _, _, _, _, _, B, K, L = fan(q, Q, J, C, b)
    M = mul(C, Y)
    top = Ball(x, twice(b), F(J, W.Z, x, x))
    step = every([(j, J), (Y, suc(Q)), (h, L), (x, twice(b)), (c, q), (u, M), (w, B), (y, M)],
             [rank(q, m, j, Y), LE(mul(q, Y), Q), F(suc(j), h, x, ap(M, c, u)), E(j, Y, w, B, y, u)],
             F(j, ap(K, h, w), x, y))
    return [functional(Q, J, C, b, F), top, step]


def prove():
    q, m, Q, J, C, b, j, p, Y, h, g, c, u, w = vv(2737, 14)
    Z, O = W.Z, W.O
    _, _, _, _, _, B, K, L = fan(q, Q, J, C, b)
    base = base_laws(q, m, J, Q)
    hs = [*base, LT(Z, C), *fixed_laws(q, m, Q, J, C, b)]
    *ground, fun, top, step = map(hyp, hs)
    tape = apply(at(reuse.copy('adaptive_tape'), q, m, Q, J, C, b), *ground, fun)

    def end(j, p, x, v):
        return endpoint0(q, m, Q, J, C, j, p, x, v)

    def start():
        x = V(142)
        lx = hyp(LT(x, twice(b)))
        pl, empty, _, _ = split(inst(tape, x, lx), 4)
        value = pair(empty, inst(top, x, lx))
        return intro_all([(x, twice(b))], give(end(J, Z, x, x), Z, pl, value))

    def bottom():
        x, v, r = vv(1372, 3)
        idx = [(p, L), (x, twice(b)), (v, C), (r, C)]
        lp, lx, lv, lr = [p for _, p in slots0(idx)]
        unique = split(inst(tape, x, lx), 4)[2]
        first, second = hyp(end(Z, p, x, v)), hyp(end(Z, p, x, r))
        large = right(pa(12, Q, C), D.factor(proj(proj(ground[3], 0), 0), C))

        def compare(lh, one, lg, two):
            tag1, f1 = split(one)
            tag2, f2 = split(two)
            eq = apply(many(unique, (Z, at(D.zgt, J)), (p, lp), (h, lh), (g, lg)), tag1, tag2)
            aligned = rw(flip(eq), lambda t: fixed(Z, t, x, r), f2)
            test = many(fun, (Z, at(D.zgt, J)), (h, lh), (x, lx), (v, lt_le(lv, large)), (r, lt_le(lr, large)))
            return apply(test, f1, aligned)
        hit = get(first, h, lambda *ar: get(second, g, lambda *bs: compare(*ar, *bs)))
        return intro_all(idx, intros([first.f, second.f], hit))

    def advance():
        l, x, v, y = vv(1870, 4)
        M = mul(C, Y)
        idx = [(j, J), (p, L), (Y, suc(Q))]
        tail = [(l, K), (x, twice(b)), (v, mul(q, M)), (y, M)]
        lj, lp, ly, ll, lx, lv, ly0 = [p for _, p in slots0(idx + tail)]
        ry, fit = map(hyp, [rank(q, m, j, Y), LE(mul(q, Y), Q)])
        first = hyp(end(suc(j), p, x, v))
        move = hyp(Bex(V(1820), q, Bex(V(1821), M, Bex(V(1822), B, conj(
             EQ(v, ap(M, V(1820), V(1821))), code(B, V(1820), l, V(1822)), walk(j, Y, V(1822), B, y, V(1821)))))))
        extend = split(inst(tape, x, lx), 4)[3]
        eq, _, _ = setup_normal()
        bound = lt_le(lv, left(eq(mul(C, mul(q, Y)), mul(q, M)), P.scale(C, fit)))
        pb = lt_le(proj(ground[2], 0), grow_le(proj(ground[2], 0), 15))

        def apply_word(lh, old, lc, lu, lw, action):
            valid, here = split(old)
            point, word, reads = split(action, 3)
            chosen = choice(q, m, Q, C, j, h, x, l, w)
            tag = intro_exists(chosen, [(Y, ly), (v, bound), (c, lc), (u, lu)], pack(ry, fit, here, point, lw, word))
            lw0 = lt_le(lw, D.factor(pb, B))
            small, after = split(apply(many(extend, (j, lj), (p, lp), (h, lh), (l, ll), (w, lw0)), valid, tag))
            typed = many(step, (j, lj), (Y, ly), (h, lh), (x, lx), (c, lc), (u, lu), (w, lw), (y, ly0))
            value = apply(typed, ry, fit, rw(point, lambda t: fixed(suc(j), h, x, t), here), reads)
            return give(end(j, ap(K, p, l), x, y), ap(K, h, w), small, pair(after, value))
        out = get(first, h, lambda *ar: wrap_ex(move, [c, u, w], lambda *bs: apply_word(*ar, *bs)))
        return intro_all(idx, intros([ry.f, fit.f], intro_all(tail, intros([first.f, move.f], out))))
    return gens([q, m, Q, J, C, b], intros(hs, pack(start(), bottom(), advance())))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
