"""A shear reads a lower bit on the other lane. Its weight grows by at most 32."""
from geometry import *


def prove(coords):
    i, z, y, M, j = vv(1921, 5)
    di, dm = hyp(dy(i)), hyp(dy(M))
    norm, adj, derive = setup_normal()

    def entry(k):
        j0 = src(k, i)
        q = dest(k, i)
        n = 4**distance(k) * (2 if direction(k) else 1)
        p = 1 if direction(k) else 2
        sq = mul(i, i)
        bound = derive(q, mul(num(32), j0), pa(5, mul(num(32 * p - n), sq)))
        low = derive(j0, q, pa(5, mul(num(n - p), sq)))
        ds = side_laws(coords, i, i, di, di, not direction(k))[0]
        u = V(1926)
        claim = mask(k, j0, z)

        def impossible(_, data):
            du, e, _ = split(data, 3)
            v = moved(u, distance(k))
            dv = increase(u, du, distance(k))
            no = split(law(coords, v, i, dv, di) if direction(k) else law(coords, i, v, di, dv), 3)[2]
            return absurd(e if direction(k) else flip(e), no, -claim)
        no = prove_by_contra(claim, hyp(claim), get(hyp(claim), u, impossible))
        return gens([i, z], intro(di.f, pack(ds, low, bound, no)))
    shifts = pack(*(entry(k) for k in range(8, 12)))

    def data(k):
        return split(shifts, 4)[k - 8]

    def support(k):
        present = hyp(mask(k, j, z))
        target = LE(j, window(z))
        if not k:
            result = absurd(present, never(), target)
        elif k >= 12:
            bound = derive(flip_index(k), window(z), pa(5, mul(num(32), z)), pa(5, num(32 - (1 << (k - 12)))))
            result = left(flip(present), bound)
        else:
            def given(_, raw):
                di, e, b = split(raw, 3)
                ds, _, up, _ = split(law(data(k), i, z, di), 4)
                limit = le_le(positive_digit(src(k, i), z, ds, b), weak_lt(max0(z)))
                return left(e, le_le(up, P.scale(num(32), limit)))
            result = get(present, i, given)
        return gens([j, z], intro(present.f, result))

    def stable(k):
        dj, lj = hyp(dy(j)), hyp(LT(j, M))
        bits = V(2450)
        low = Ball(bits, M, IF(dy(bits), iff(bit(bits, z), bit(bits, y))))

        def rule(changed):
            base = edge(k, M, z, y) if changed else low
            if k < 8 or k >= 12:
                out = same_bit(mask(k, j, z))
            else:
                def direction0(a, b, rev):
                    def read(li, raw):
                        di, e, flag = split(raw, 3)
                        ds, short, _, no = split(law(data(k), i, z, di), 4)
                        s = src(k, i)
                        ls = le_lt(right(e, short), lj)
                        one = law(hyp(base), s, ls, ds)
                        if changed:
                            one = boole(iff(bit(s, z), bit(s, y)), [bit(s, z), bit(s, y), mask(k, s, z)], one, no)
                        actual = use(proj(one, rev), flag)
                        return give(mask(k, j, b), i, li, pack(di, e, actual))
                    return get(hyp(mask(k, j, a)), i, read)
                out = equiv(mask(k, j, z), mask(k, j, y), direction0(z, y, 0), direction0(y, z, 1))
            return intro(base, out)
        return gens([M, z, y, j], intros([lj.f, dj.f], pair(rule(False), rule(True))))
    return pack(shifts, pack(*(support(k) for k in moves)), pack(*(stable(k) for k in moves)))


if __name__ == '__main__':
    certify(prove)
