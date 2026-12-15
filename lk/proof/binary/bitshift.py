"""The last bit and the remaining coefficients of 2x and 2x+1."""
from polybase import *


def prove():
    x, i, q, r = vv(2600, 4)
    O, Z = W.O, W.Z
    di = hyp(dy(i))
    pi = proj(di, 0)

    def digit(odd):
        b = O if odd else Z
        m = make(x, odd)
        small = at(D.gt, O) if odd else twice_pos(pa(6))
        low = value(O, x, m, eq(m, add(mul(twice(O), x), b)), small, pa(6))
        low = use(proj(low, 1), pa(15, O)) if odd else prove_by_contra(bit(O, m), pa(6), use(proj(low, 0), hyp(bit(O, m))))

        def read(_, lr, e):
            nr = make(r, odd)

            def raised(a, b, h):
                lt = twice_lt(h)
                if not odd:
                    return lt
                return L(eq(add(suc(a), a), suc(twice(a))), le_lt(D.add_r(D.discard(a, b, h), a), D.add_l(b, h)))
            er = trans(lift(e, lambda a: make(a, odd)), eq(make(add(mul(twice(i), q), r), odd), add(mul(twice(twice(i)), q), nr)))
            here = value(twice(i), q, m, er, raised(r, twice(i), lr), twice_pos(pi))
            old = value(i, q, x, e, lr, pi)
            ge = hyp(LE(i, r))
            mle = le_le(plus_bounds(ge, ge), D.in_sum(twice(r), O)) if odd else plus_bounds(ge, ge)
            no = prove_by_contra(LT(r, i), raised(r, i, hyp(LT(r, i))), hyp(LE(twice(i), nr)))
            return join(here, equiv(LE(twice(i), nr), LE(i, r), no, mle), reflect(old))
        higher = wrap_ex(law(D.div, twice(i), twice_pos(pi), x), [q, r], read)
        return pair(low, gen(i, intro(di.f, higher)))
    return gen(x, pair(digit(False), digit(True)))


if __name__ == '__main__':
    main(prove)
