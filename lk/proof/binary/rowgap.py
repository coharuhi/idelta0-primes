"""Each first row has exactly one more weighted divisor position than the half-code row needs."""
from divisorcount import *
from rowshift import half_in_row, half_unique, select, lowerrow, lead_row


class ShortDomain(PriceDomain):
    def __init__(self):
        super().__init__()
        self.exact, self.strict = split(self.prior('divisorcount'))


def matrix_frame(m):
    return [*frame(m), dy(m), LT(W.O, m)]


def prove():
    mod = ShortDomain()
    m, a, t, s, l, e, d = vv(3080, 7)
    i, u, v = V(2661), V(2663), V(2664)
    j = V(471)
    dm, high = map(hyp, [dy(m), LT(W.O, m)])
    args = [*CT.frm, m, *map(hyp, frame(m))]
    n = width(m)
    exact = at(mod.exact, *CT.frm, m)
    bits, _, step = split(law(previous('maskstep'), *args), 3)
    idx = [(i, m), (u, CT.bound(n)), (v, CT.bound(n))]
    li, lu, lv = [hyp(LT(x, b)) for x, b in idx]
    point = add(m, i)
    hp = lead_row(m, i, dm, li)
    row0 = items(m, point, u)
    row1 = lambda j: lowerrow(m, i, j)
    row2 = CT.scan0(n, row1, n, v)

    def half(_, em):
        da = law(row.half, a, rw(flip(em), dy, dm))
        am = H(em, add_pos_left(a, proj(da, 0)))

        def digit(odd, fix):
            lt = half_in_row(m, i, t, odd, fix, li)
            short = H(flip(em), lt)
            lv0 = hyp(LT(t, a))
            if odd:
                small = L(eq(add(suc(t), t), make(t, odd)), le_lt(D.add_r(D.discard(t, a, lv0), t), D.add_l(a, lv0)))
            else:
                small = twice_lt(lv0)
            lo = prove_by_contra(lv0.f, small, right(fix, D.left(flip(em), D.in_sum(m, i))))
            ht = pack(da, lo, short)
            other = select(fix if not odd else EQ(point, twice(t)), fix if odd else EQ(point, suc(twice(t))), odd)

            def same(_, entry):
                match = half_unique(point, s, t, proj(entry, 0), other)
                return rw(match, lambda a: mark(m, a, j), proj(entry, 1))
            implies = intro_all([(j, n)], intro(row1(j), get(hyp(row1(j)), s, same)))
            col = CT.Count(n, lambda j: mark(m, t, j))
            mono = CT.sum_bound(n, [CT.Count(n, row1), col], implies)

            def take(ls, hits):
                le, ld, ll = ls
                he, hd, hl = hits
                first = law(exact, m, point, *args[5:], pa(15, m), hp, u, lu, e, le, hyp(row0), he)
                second = law(exact, a, t, *args[5:], weak_lt(am), ht, l, ll, d, ld, hl, hd)
                de = law(step, a, da, e, le, d, ld, rw(flip(em), lambda a: masks(m, a, e), he), hd)
                advance = use(proj(de, 1), am)
                lower = law(mono, v, lv, l, ll, hyp(row2), hl)
                return right(combine(lift(second, suc), flip(advance), flip(first)), D.add_r(lower, W.O))
            return choose_all([(e, at(bits, m)), (d, at(bits, a)), (l, at(col.exists, n))], take)
        return binary_cases(point, t, digit)
    result = get(Y.is_even(dm, high), a, half)
    rows = intro_all(idx, intros([row0, row2], result))
    return mod.finish(gens([*CT.frm, m], intros(matrix_frame(m), rows)))


if __name__ == '__main__':
    run(prove)
