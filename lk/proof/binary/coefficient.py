"""Convolution coefficient as a bounded parity. The support never passes ordinary x*y."""
from polybase import *


def prove():
    x, y, t, i, j, u = vv(2641, 6)
    O = W.O
    test = lambda a: cell(x, y, t, a)
    state = lambda a: parity_at(test, a)
    first, step, _, _ = split(instpred('bitscan', test), 4)
    dt, di = hyp(dy(t)), hyp(dy(i))
    off = hyp(LT(mul(x, y), t))

    def none(_, h):
        eq0, bx, by = split(h, 3)
        dj = law(E0.divisor(), t, i, j, dt, eq0)
        left = positive_digit(i, x, di, bx)
        right0 = positive_digit(j, y, dj, by)
        px = lt_le(proj(di, 0), left)
        le = le_le(D.times_r(left, proj(dj, 0)), D.times_l(px, right0))
        return D.left(eq0, le)
    missing = prove_by_contra(test(i), off, get(hyp(test(i)), j, none))
    clear = gen(i, intro(di.f, missing))
    base = prove_by_contra(state(O), use(proj(first, 0), hyp(state(O))), law(clear, O, Y.dy_one()))

    def advance(a, da, ih):
        f = law(step, a, da)
        return boole(-state(twice(a)), [state(twice(a)), state(a), test(twice(a))], ih, law(clear, twice(a), dbl(a, da)), f)
    void = dyadic(u, lambda a: -state(a), base, advance)
    vanish = gen(t, intros([dt.f, off.f], law(void, t, dt)))

    def single(_, g):
        e, bx, by = split(g, 3)
        return pair(bx, rw(trans(flip(Y.one_l(j)), e), lambda v: bit(v, y), by))
    rhs = AND(bit(O, x), bit(O, y))
    cell1 = cell(x, y, O, O)
    back = give(cell1, O, max0(O), pack(pa(10, O), *split(hyp(rhs))))
    one = join(at(gen(t, first), O), equiv(cell1, rhs, get(hyp(cell1), j, single), back))
    return gens([x, y], pack(vanish, one, gen(t, step)))


if __name__ == '__main__':
    main(prove)
