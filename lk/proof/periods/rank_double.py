"""Double a rank by squaring its witness. No rank bound is needed for this direction."""
from source175 import *
from domains import rank


def prove():
    B, m, j, x, l, p = vv(860, 6)
    O = W.O
    hs = [LT(W.Z, m), EQ(B, suc(m)), rank(B, m, j, x)]
    pm, base, tag = map(hyp, hs)
    dx, info = split(tag)
    square = mul(x, x)
    result = rank(B, m, twice(j), square)
    v, k = vv(280, 2)
    inner = parts(result, 2)[1]

    def enter(ll, data):
        old, residue = split(data)
        # Cancel l from x+l=1+(m+1)l.
        mid = add(O, mul(m, l))
        combined = combine(old, lift(base, lambda b: add(O, mul(b, l))), eq(add(O, mul(suc(m), l)), add(mid, l)))
        exact = cancel_left(combine(pa(3, l, x), combined, pa(3, mid, l)), x, mid)
        a = add(twice(l), mul(m, mul(l, l)))
        out = add(O, mul(m, a))
        value = trans(P.both(exact, exact, mul), eq(mul(mid, mid), out))
        first = combine(lift(value, lambda y: add(y, a)), eq(add(out, a), add(O, mul(suc(m), a))),
                      lift(flip(base), lambda b: add(O, mul(b, a))))
        small = le_le(D.factor(pm, a), right(flip(value), right(pa(3, mul(m, a), O), D.in_sum(mul(m, a), O))))

        def replace(lp, f):
            b = add(twice(p), mul(l, l))
            # Only replace the two linear occurrences of l.
            w = add(mul(m, p), j)
            second = trans(lift(f, lambda z: add(twice(z), mul(m, mul(l, l)))),
                eq(add(twice(w), mul(m, mul(l, l))), add(mul(m, b), twice(j))))
            cheap = le_le(D.factor(pm, b), right(flip(second), D.in_sum(mul(m, b), twice(j))))
            inside = give(Bex(k, suc(square), EQ(a, add(mul(m, k), twice(j)))), b, under(le_le(cheap, small)), second)
            return give(inner, a, under(small), pair(first, inside))
        return get(residue, p, replace)
    claim = pair(mult(Y.products(), dx, dx), get(info, l, enter))
    assert claim.f == result
    return gens([B, m, j, x], intros(hs, claim))


if __name__ == '__main__':
    run(prove)
