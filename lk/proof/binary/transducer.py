"""Partial determinism suffices for uniqueness. Totality is inherited separately."""
from letterrun import *


def controls(K, F=letter):
    l, s, x, y = vv(3704, 4)
    slots = [(l, num(16)), (s, K)]
    return [every([*slots, (x, K), (y, K)], [F(l, s, x), F(l, s, y)], EQ(x, y)), every(slots, [], Bex(x, K, F(l, s, x)))]


def outputs(K, D0, T, d, F=letter):
    w, s, x, y = vv(3708, 4)

    def val(t):
        return evaluate(K, D0, T, d, w, s, t, F)
    slots = [(w, wordsize(d)), (s, K)]
    return [every([*slots, (x, K), (y, K)], [val(x), val(y)], EQ(x, y)), every(slots, [], Bex(x, K, val(x)))]


def prove():
    K, D0, T, d, w0, l, u, v = vv(3712, 8)
    O = W.O
    B = num(16)
    fs = frame(K, D0, T)
    identity, extend = split(law(previous('letterrun'), K, D0, T, *map(hyp, fs)))
    w, s, x, y = vv(3708, 4)
    ls, lx, ly = map(hyp, [LT(s, K), LT(x, K), LT(y, K)])

    def val(d, t):
        return evaluate(K, D0, T, d, w, s, t)
    base, exact = split(law(identity, w, s, ls))
    same0 = trans(law(exact, x, lx, hyp(val(O, x))), flip(law(exact, y, ly, hyp(val(O, y)))))
    pairs = [(s, K), (x, K), (y, K)]
    start0 = intro_all([(w, wordsize(O)), *pairs], intros([val(O, x), val(O, y)], same0))
    start1 = intro_all([(w, wordsize(O)), (s, K)], give(Bex(x, K, val(O, x)), s, ls, base))

    def solve(index, start):
        control = hyp(controls(K)[index])

        def result(i):
            return outputs(K, D0, T, i)[index]

        def prop(i):
            return IF(LE(i, D0), result(i))

        def advance(j, dj, ih):
            more = twice(j)
            big = hyp(LE(more, D0))
            short = lt_le(add_pos_left(j, proj(dj, 0)), big)
            now = use(ih, weak_lt(short))
            bound = hyp(LT(w, wordsize(more)))

            def read(_, ll, ew):
                rem = ap(B, w0, l)
                hit = H(next_word(j), bound)
                low = proj(proj(at(split(law(previous('radix_cut'), B, w0, l, positive16(), ll), 3)[0], wordsize(j)), 0), 1)
                lw = use(low, L(ew, hit))
                room = lt_le(lw, growth_le(weak_lt(short), 2))

                def step(z, lz):
                    return law(extend, j, w0, s, l, z, short, dj, room, ls, ll, lz)
                old = many(now, (w0, lw), (s, ls))
                if index:
                    def take(lu, prev):
                        def choose(lx, move):
                            p = give(step_test(K, D0, T, j, w0, s, l, x), u, lu, pair(prev, move))
                            q = use(proj(step(x, lx), 0), p)
                            raw = rw(flip(ew), lambda r: evaluate(K, D0, T, more, r, s, x), q)
                            return give(Bex(x, K, val(more, x)), x, lx, raw)
                        return get(many(control, (l, ll), (u, lu)), x, choose)
                    return get(old, u, take)

                def less(z, lz):
                    q = rw(ew, lambda r: evaluate(K, D0, T, more, r, s, z), hyp(val(more, z)))
                    return use(proj(step(z, lz), 1), q)

                def compare(lu, a, lv, b):
                    first, one = split(a)
                    second, two = split(b)
                    e = apply(many(old, (u, lu), (v, lv)), first, second)
                    graph = rw(flip(e), lambda i: letter(l, i, y), two)
                    return apply(many(control, (l, ll), (u, lu), (x, lx), (y, ly)), one, graph)
                return get(less(x, lx), u, lambda *ar: get(less(y, ly), v, lambda *bs: compare(*ar, *bs)))
            r = wrap_ex(law(D.div, B, positive16(), w), [w0, l], read)
            if not index:
                r = intro_all([(x, K), (y, K)], intros([val(more, x), val(more, y)], r))
            return intro(big.f, intro_all([(w, wordsize(more)), (s, K)], r))
        return intro(control.f, dyadic(d, prop, intro(LE(O, D0), start), advance, 3720))
    return gens([K, D0, T], intros(fs, pack(identity, extend, solve(0, start0), solve(1, start1))))


if __name__ == '__main__':
    main(prove)
