"""At width 2d the first point of the right child is obtained by toggling mask d."""
from tree_data import *
from polybase import lowbit, highbit, half_or_one, dyadic


def prove():
    u, d, p, j = V(1290), V(1291), V(1292), V(2450)
    t = V(1293)

    def goal(d):
        return change(u, d, mul(d, twice(p)), mul(d, suc(twice(p))))

    def step0(d):
        x, y = mul(d, twice(p)), mul(d, suc(twice(p)))
        return iff(bit(j, y), xor(bit(j, x), EQ(j, d)))
    dj = hyp(dy(j))
    lj = hyp(LT(j, u))

    def simple(j):
        return iff(bit(j, suc(twice(p))), xor(bit(j, twice(p)), EQ(j, W.O)))

    def first(e):
        z = W.O
        return rw(e, simple, boole(simple(z), [bit(z, suc(twice(p))), bit(z, twice(p)), EQ(z, z)], lowbit(p, True), lowbit(p, False), refl(z)))

    def higher(e, dt):
        x, y = twice(p), suc(twice(p))
        above = le_lt(use(pa(7, t), proj(dt, 0)), add_pos_left(t, proj(dt, 0)))
        v = twice(t)
        out = boole(simple(v), [bit(v, y), bit(v, x), EQ(v, W.O), bit(t, p)],
                  highbit(p, True, t, dt), highbit(p, False, t, dt), neflip(neq(above)))
        return rw(e, simple, out)
    at_one = half_or_one(j, dj, t, first, higher)
    start = intro_all([(j, u)], intro(dj.f, at_one))
    start = rw(flip(Y.one_l(twice(p))), lambda v: change(u, W.O, v, suc(twice(p))), start)
    start = rw(flip(Y.one_l(suc(twice(p)))), lambda v: change(u, W.O, mul(W.O, twice(p)), v), start)

    def advance(a, da, prev):
        x, y = mul(a, twice(p)), mul(a, suc(twice(p)))

        def target(j):
            return iff(bit(j, twice(y)), xor(bit(j, twice(x)), EQ(j, twice(a))))

        def low(e):
            z = W.O
            small = le_lt(use(pa(7, a), proj(da, 0)), add_pos_left(a, proj(da, 0)))
            pr = boole(target(z), [bit(z, twice(y)), bit(z, twice(x)), EQ(z, twice(a))],
                     lowbit(x, False), lowbit(y, False), neq(small))
            return rw(e, target, pr)

        def high(e, dt):
            v = twice(t)
            lt = lt_trans(H(e, add_pos_left(t, proj(dt, 0))), lj)
            old = law(prev, t, lt, dt)
            h = hyp(EQ(v, twice(a)))
            l = Y.halve_le(same_le(h))
            r = Y.halve_le(same_le(flip(h)))
            doubled = equiv(EQ(v, twice(a)), EQ(t, a), D.anti(l, r), lift(hyp(EQ(t, a)), twice))
            out = boole(target(v), [bit(v, twice(y)), bit(v, twice(x)), EQ(v, twice(a)), bit(t, x), bit(t, y), EQ(t, a)],
                     old, doubled, highbit(x, False, t, dt), highbit(y, False, t, dt))
            return rw(e, target, out)
        body = half_or_one(j, dj, t, low, high)
        return intro_all([(j, u)], intro(dj.f, rw(eq(twice(y), mul(twice(a), suc(twice(p)))),
            lambda v: iff(bit(j, v), xor(bit(j, mul(twice(a), twice(p))), EQ(j, twice(a)))),
            rw(eq(twice(x), mul(twice(a), twice(p))), lambda v: iff(bit(j, twice(y)), xor(bit(j, v), EQ(j, twice(a)))), body))))
    return gens([u, p], dyadic(d, goal, start, advance))


if __name__ == '__main__':
    run(prove)
