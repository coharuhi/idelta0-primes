"""Truncating a lifted transition gives the prescribed edge on the small cube."""
from geometry import *


def prove(lowres, bounds):
    M, z, t, u, y = vv(1939, 5)
    j = V(2450)
    dm, ly, r = map(hyp, [dy(M), LT(y, M), residue(M, z, u)])
    low = law(proj(law(lowres, M, z, dm), 0), u, r)
    to = law(proj(law(lowres, M, t, dm), 1), y, ly)
    stable = split(bounds, 3)[2]
    dj, lj = hyp(dy(j)), hyp(LT(j, M))
    bits = law(low, j, lj, dj)

    def solve(k):
        a, b = hyp(exact(k, z, t)), hyp(edge(k, M, u, y))
        top = law(a, j, dj)
        bottom = law(b, j, lj, dj)
        same = use(proj(law(by_move(stable, k), M, z, u, j, lj, dj), 0), low)
        change = distinct_bits(iff(bit(j, t), bit(j, y)), [bit(j, t), bit(j, y), bit(j, z), bit(j, u), mask(k, j, z), mask(k, j, u)],
                      bits, top, bottom, same)
        return intros([a.f, b.f], use(to, intro_all([(j, M)], intro(dj.f, change))))
    return gens([M, z, t, u, y], intros([dm.f, ly.f, r.f], pack(*(solve(k) for k in moves))))


if __name__ == '__main__':
    certify(prove)
