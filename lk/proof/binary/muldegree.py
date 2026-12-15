"""Leading monomials multiply. Induct on the mask of the right argument."""
from adddegree import *


def prove():
    mod = Module()
    addlaw = mod.prior('adddegree')
    x, a, b, y, z, v = vv(2730, 6)
    hx = hyp(lead(x, a))
    da, _, ux = split(hx, 3)
    O = W.O

    def statement(b):
        return Ball(y, twice(b), Ball(z, upper(mul(x, y)), chain(LE(b, y), polymul(x, y, z), lead(z, mul(a, b)))))
    graph0 = hyp(polymul(x, y, z))

    def close(b, p):
        return intro_all([(y, twice(b)), (z, upper(mul(x, y)))], intros([LE(b, y), graph0.f], p))

    def seed():
        c = mod.calc()
        e = D.anti(D.from_succ(y, O, hyp(LT(y, twice(O)))), hyp(LE(O, y)))
        value = combine(flip(c.match(M(x, y), z, graph0)), c.mul(refl(x), e), c.law('*1', x))
        s = rw(flip(value), lambda t: lead(t, a), hx)
        return close(O, c.finish(rw(flip(pa(10, a)), lambda t: lead(z, t), s)))

    def advance(k, dk, ih):
        h = twice(k)
        low = hyp(LE(h, y))
        high = hyp(LT(y, twice(h)))

        def step(odd, e):
            c = mod.calc()
            u = make(v, odd)
            # h <= 2v+e < 2h, hence k <= v < h.
            add0 = D.in_sum(twice(v), O) if odd else pa(15, twice(v))
            upper_v = prove_by_contra(LE(h, v), le_lt(add0, L(e, high)), plus_bounds(hyp(LE(h, v)), hyp(LE(h, v))))
            small = hyp(LT(v, k))
            if odd:
                short = L(eq(add(suc(v), v), u), le_lt(D.add_r(D.discard(v, k, small), v), D.add_l(k, small)))
            else:
                short = twice_lt(small)
            lower_v = prove_by_contra(small.f, short, right(e, low))
            w = M(x, v)
            old = law(ih, v, upper_v, c.val(w), c.bounds[c.val(w)], lower_v, c.graph(w))
            ak = mul(a, k)
            raised = mod.laws(c.val(w), ak, old)[1]
            if odd:
                short_x = lt_le(ux, plus_bounds(D.factor(proj(dk, 0), a), D.factor(proj(dk, 0), a)))
                short_x = H(lift(pa(12, k, a), twice), short_x)
                s = X(sh(w), x)
                plus = law(addlaw, c.val(sh(w)), x, c.val(s), twice(ak), c.graph(s))
                raised = apply(proj(proj(plus, 1), 0), raised, short_x)
            arg = combine(flip(c.match(M(x, y), z, graph0)), c.mul(refl(x), e), c.law('odd' if odd else 'even', x, v))
            result = rw(flip(arg), lambda t: lead(t, twice(ak)), raised)
            return c.finish(rw(flip(pa(14, a, k, k)), lambda t: lead(z, t), result))
        return close(h, binary_cases(y, v, step))
    proved = dyadic(b, statement, seed(), advance)
    hy = hyp(lead(y, b))
    db, l, u = split(hy, 3)
    r = law(proved, b, db, y, u, z, proj(graph0, 0), l, graph0)
    return mod.finish(gens([x, y, z, a, b], intros([hx.f, hy.f, graph0.f], r)))


if __name__ == '__main__':
    main(prove)
