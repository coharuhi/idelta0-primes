"""A single lifted result works at all bit positions and fits the next word budget."""
from geometry import *


def prove(bounds, edges, top):
    j, N, z, t, i = vv(1934, 5)
    O, Z = W.O, W.Z
    dn = hyp(dy(N))
    room = hyp(LE(cube_band(z), N))
    _, _, derive = setup_normal()
    positive = at(D.zgt, z)
    bound = window(z)
    low = lt_le(max0(z), D.factor(at(D.zgt, num(31)), suc(z)))
    high = derive(twice(bound), cube_band(z), pa(5, mul(num(192), suc(z))))
    pb = lt_le(positive, D.factor(at(D.zgt, num(31)), suc(z)))
    zero = lt_le(pb, le_le(D.in_sum(bound, bound), high))
    bz = le_le(D.in_sum(bound, bound), le_le(high, room))
    present = proj(law(edges, N, dn, z), 1)
    available, leading = split(top)
    support = split(bounds, 3)[1]

    def solve(k):
        full = split(by_move(present, k), 3)[0]
        goal = Bex(t, cube_band(z), exact(k, z, t))

        def take(lt, e):
            dj = hyp(dy(j))

            def tail(large):
                excess = lt_le(add_pos_left(bound, pb), le_le(le_le(high, room), large))
                no = prove_by_contra(mask(k, j, z), excess, law(by_move(support, k), j, z, hyp(mask(k, j, z))))
                missing = blank(j, z, dj, lt_le(low, le_le(bz, large)))
                old = blank(j, t, dj, lt_le(lt, large))
                return boole(iff(bit(j, t), xor(bit(j, z), mask(k, j, z))), [bit(j, t), bit(j, z), mask(k, j, z)], old, missing, no)
            allbits = gen(j, intro(dj.f, by_cases(LT(j, N), lambda l: law(e, j, l, dj), tail)))

            def positive0(pt):
                def head(_, data):
                    di, _, hi = split(data, 3)
                    seen = split(law(leading, t, i, data), 4)[0]
                    huge = hyp(LT(bound, i))
                    small = blank(i, z, di, lt_trans(low, huge))
                    no = prove_by_contra(mask(k, i, z), huge, law(by_move(support, k), i, z, hyp(mask(k, i, z))))
                    bad = boole(-bit(i, t), [bit(i, t), bit(i, z), mask(k, i, z)], law(allbits, i, di), small, no)
                    cap = prove_by_contra(huge.f, seen, bad)
                    return lt_le(hi, le_le(plus_bounds(cap, cap), high))
                return get(law(available, t, pt), i, head)
            fit = caseZero(t, lambda e: L(e, zero), positive0)
            return give(goal, t, fit, allbits)
        return get(full, t, take)
    return gens([N, z], intros([dn.f, room.f], pack(*(solve(k) for k in moves))))


if __name__ == '__main__':
    certify(prove)
