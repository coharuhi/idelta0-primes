"""Decode the geometric mask on one lane. Its other lane is unchanged."""
from geometry import *


def prove(coords, reads):
    z, y, i, j = vv(1952, 4)
    di = hyp(dy(i))
    _, single, shift1, shift2 = split(reads, 4)

    def solve(k, odd):
        c = coord(i, odd)
        f = mask(k, c, z)
        src0 = hyp(wide_lane(z, y, not odd))

        def compare(a, da, e):
            if direction(k) == odd:
                return use(side_laws(coords, a, i, da, di, odd)[2], e)
            u, v, p, q = (a, i, da, di) if direction(k) else (i, a, di, da)
            neq = split(law(coords, u, v, p, q), 3)[2]
            return absurd(e if direction(k) else flip(e), neq, -f)
        if k == 0:
            out = never()
        elif k >= 12:
            a = amount(k, y)
            da = Y.dy_one() if k < 14 else dbl(W.O, Y.dy_one())
            see = compare(a, da, flip(hyp(f)))
            if direction(k) == odd:
                e = hyp(EQ(i, a))
                opposite = lift(e, lambda u: coord(u, odd))
                raw = equiv(f, e.f, flip(see), opposite)
                out = join(raw, reflect(law(single, a, i, da, di)))
            else:
                out = prove_by_contra(f, hyp(f), see)
        else:
            def at_j(_, data):
                dj, e, b = split(data, 3)
                a = moved(j, distance(k))
                da = increase(j, dj, distance(k))
                fixed = compare(a, da, e)
                if odd != direction(k):
                    return fixed
                flag = use(proj(law(src0, j, dj), 1), b)
                le = pa(15, j)
                for _ in range(distance(k)):
                    t = D.data(le)[0]
                    le = le_le(le, D.in_sum(t, t))
                return give(shifted_bit(i, y, distance(k)), j, under(right(fixed, le)), pack(dj, fixed, flag))
            left0 = get(hyp(f), j, at_j)
            if odd != direction(k):
                out = prove_by_contra(f, hyp(f), left0)
            else:
                def backward(lj, data):
                    dj, e, b = split(data, 3)
                    flag = use(proj(law(src0, j, dj), 0), b)
                    tag = lift(e, lambda x: coord(x, odd))
                    le = le_le(last_le(lj), below_coord(i, di, odd))
                    return give(f, j, under(le), pack(dj, tag, flag))
                s = shifted_bit(i, y, distance(k))
                raw = equiv(f, s, left0, get(hyp(s), j, backward))
                out = join(raw, reflect(law(shift1 if k >= 10 else shift2, y, i, di)))
        return intro(src0.f, out)
    return gens([z, y, i], intro(di.f, pack(*(pair(solve(k, False), solve(k, True)) for k in moves))))


if __name__ == '__main__':
    certify(prove)
