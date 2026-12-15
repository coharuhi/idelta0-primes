"""Both threshold questions for a signed pair have the intended cut, including zero and 2C^2."""
from matrix_data import *


def prove():
    K, u, c, i, j, y, s, t = vs = vv(1006, 8)
    cap = suc(c)
    hs = [list_rules(K, u, c, signed0)[1], LT(i, K), LT(j, K), LT(y, u)]
    one, li, lj, ly = map(hyp, hs)

    def agree(i, li, a, b, x, z):
        row = many(one, (i, li), (y, ly))

        def component(side):
            v, lv = [a, b][side]
            w, lw = [x, z][side]
            r, d = vv(1014, 2)

            def first(lr, F):
                def second(ld, G):
                    A = [(v, lv), (r, lr)]
                    B = [(w, lw), (d, ld)]
                    if side:
                        A.reverse()
                        B.reverse()
                    return proj(apply(many(row, *A, *B), F, G), side)
                return get(hyp(single(c, signed0, side, i, y, w)), d, second)
            return get(hyp(single(c, signed0, side, i, y, v)), r, first)
        return component(0), component(1)

    def side0(side):
        val = product_record(c, signed0, side, i, j, y, s)
        query = product_test(c, signed0, side, i, j, y, t)
        A, B = vv(1016, 4), vv(1020, 4)

        def take(*ar):
            *limits, data = ar
            left0, right0, match = split(data, 3)

            def other(*ar):
                *lims, raw = ar
                first, second, short = split(raw, 3)
                args = list(zip(A + B, limits + lims))

                def both(k, L, pos, F, G):
                    vals = [*args[pos:pos + 2], *args[pos + 4:pos + 6]]
                    answer = agree(k, L, *vals)

                    def use0(f):
                        for proof in split(F) + split(G):
                            f = cut(proof, f)
                        return f
                    return [use0(p) for p in answer]
                ab = both(i, li, 0, left0, first)
                fg = both(j, lj, 2, right0, second)
                if side:
                    fg.reverse()
                prod = P.both(P.both(ab[0], fg[0], mul), P.both(ab[1], fg[1], mul), add)
                return H(flip(trans(match, prod)), short)
            have = wrap_ex(hyp(query), B, other)
            back = H(match, hyp(LT(t, s)))
            again = intro_exists(query, list(zip(A, limits)), pack(left0, right0, back))
            return equiv(query, LT(t, s), have, again)
        return intro(val, wrap_ex(hyp(val), A, take))
    return gens(vs, intros(hs, pair(side0(0), side0(1))))


if __name__ == '__main__':
    run(prove)
