"""Remove 32768 rank steps by fifteen compositions, keeping the whole multiplicative factor."""
from source175 import *
from domains import rank


def prove():
    h, B, m, u, i, x, y, z, d = vv(890, 9)
    length = doubled(W.O, 15)
    hs = [LT(h, m), EQ(B, suc(m)), dy(B), rank(B, m, h, u), LE(length, h)]
    small, base, dy0, full, room = map(hyp, hs)
    prev = law(previous('rank_step'), h, B, m, small, base, dy0)

    def index(i, y):
        return rank(B, m, i, y)
    first = hyp(LE(suc(i), h))
    old = hyp(index(suc(i), y))
    jump = gens([i, y], intros([first.f, old.f], law(prev, i, y, le_lt(first, small), old)))

    def duplicate(w, b, pr):
        height = add(i, twice(w))
        fit = hyp(LE(height, h))
        end = hyp(index(height, y))
        mark = pa(2, i, w, w)
        last = law(pr, add(i, w), y, left(flip(mark), fit), rw(flip(mark), lambda t: index(t, y), end))
        target = Bex(x, y, AND(EQ(mul(mul(b, b), x), y), index(i, x)))

        def middle(lz, g):
            le = le_le(D.in_sum(add(i, w), w), left(flip(mark), fit))

            def bottom(lx, f):
                val = combine(pa(11, b, b, x), lift(proj(f, 0), lambda r: mul(b, r)), proj(g, 0))
                return give(target, x, lt_trans(lx, lz), pair(val, proj(f, 1)))
            return get(law(pr, i, z, le, proj(g, 1)), x, bottom)
        return gens([i, y], intros([fit.f, end.f], get(last, z, middle)))
    for k in range(15):
        jump = duplicate(doubled(W.O, k), rep(B, k), jump)

    def finish(d, e):
        exact = trans(pa(3, d, length), e)
        factor = law(jump, d, u, same_le(exact), rw(flip(exact), lambda j: index(j, u), full))

        def suffix(lx, f):
            a = rep(B, 15)
            return right(trans(pa(12, x, a), proj(f, 0)), D.factor(proj(proj(proj(f, 1), 0), 0), a))
        return get(factor, x, suffix)
    out = Y.gap_le(length, h, d, room, finish)
    return gens([h, B, m, u], intros(hs, out))


if __name__ == '__main__':
    run(prove)
