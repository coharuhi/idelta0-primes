"""De-interleave an integer by the masks i*i and 2*i*i. Equal lanes imply equal inputs."""
from polybase import *


def place(i, odd):
    return twice(mul(i, i)) if odd else mul(i, i)


def lane(N, z, x, odd):
    i = V(2450)
    return Ball(i, N, IF(dy(i), iff(bit(i, x), bit(place(i, odd), z))))


def prove():
    N, z, x, y, a, b, t, i = vv(3150, 8)
    O = W.O
    dn = hyp(dy(N))
    cube = previous('cube')
    ext = proj(law(cube, N, dn), 1)

    def side(odd):
        data = instpred('cube', lambda j: bit(place(j, odd), z))
        ex = gen(z, proj(law(data, N, dn), 0))
        lx, ly = hyp(LT(x, N)), hyp(LT(y, N))
        u, v = hyp(lane(N, z, x, odd)), hyp(lane(N, z, y, odd))
        j = V(2450)
        lj, dj = hyp(LT(j, N)), hyp(dy(j))
        same = join(law(u, j, lj, dj), reflect(law(v, j, lj, dj)))
        eq0 = law(ext, x, lx, y, ly, intro_all([(j, N)], intro(dj.f, same)))
        return pair(ex, gen(z, intro_all([(x, N), (y, N)], intros([u.f, v.f], eq0))))

    def formed(i):
        return Bex(t, suc(i), AND(dy(t), OR(EQ(i, place(t, False)), EQ(i, place(t, True)))))
    low = eq(O, place(O, False))
    zero = give(formed(O), O, max0(O), pair(Y.dy_one(), either(low, EQ(O, place(O, True)), False)))

    def advance(k, dk, ih):
        def take(_, g):
            dt, choice = split(g)

            def branch(odd):
                u = twice(t) if odd else t
                du = dbl(t, dt) if odd else dt
                prev = hyp(EQ(k, place(t, odd)))
                after = combine(lift(prev, twice), eq(twice(place(t, odd)), place(u, not odd)))
                hit = either(after, EQ(twice(k), place(u, odd)), not odd)
                le = D.factor(proj(du, 0), u)
                if not odd:
                    le = le_le(le, D.in_sum(mul(u, u), mul(u, u)))
                return give(formed(twice(k)), u, under(right(flip(after), le)), pair(du, hit))
            return cases(choice, branch(False), branch(True))
        return get(ih, t, take)
    table = dyadic(i, formed, zero, advance)
    j = V(2450)
    dj, lj = hyp(dy(j)), hyp(LT(j, N))

    def match(lt, g):
        dt, choice = split(g)

        def from_lane(odd, r):
            u, v = hyp(lane(N, z, r, odd)), hyp(lane(N, y, r, odd))
            tn = le_lt(last_le(lt), lj)
            common = join(reflect(law(u, t, tn, dt)), law(v, t, tn, dt))
            h = hyp(EQ(j, place(t, odd)))
            return rw(flip(h), lambda s: iff(bit(s, z), bit(s, y)), common)
        return cases(choice, from_lane(False, a), from_lane(True, b))
    agree = get(law(table, j, dj), t, match)
    both = law(ext, z, hyp(LT(z, N)), y, hyp(LT(y, N)), intro_all([(j, N)], intro(dj.f, agree)))
    tests = [lane(N, w, r, odd) for w in (z, y) for odd, r in [(False, a), (True, b)]]
    back = intro_all([(z, N), (y, N), (a, N), (b, N)], intros(tests, both))
    return gen(N, intro(dn.f, pack(side(False), side(True), back)))


if __name__ == '__main__':
    main(prove)
