"""Existence, functionality and involutivity of every geometric letter on a dyadic cube."""
from geometry import *


def prove(bounds):
    M, x, y, v = vv(1930, 4)
    dm = hyp(dy(M))
    j = V(2450)
    dj, lj = hyp(dy(j)), hyp(LT(j, M))
    ext = proj(law(previous('cube'), M, dm), 1)
    stable = split(bounds, 3)[2]

    def solve(k):
        supply = proj(law(instpred('cube', lambda t: xor(bit(t, x), mask(k, t, x))), M, dm), 0)
        e = hyp(edge(k, M, x, y))
        e2 = hyp(edge(k, M, x, v))
        here = law(e, j, lj, dj)
        after = law(e2, j, lj, dj)
        same = join(here, reflect(after))
        ly, lv = map(hyp, [LT(y, M), LT(v, M)])
        eq0 = law(ext, y, ly, v, lv, intro_all([(j, M)], intro(dj.f, same)))
        single = gens([y, v], intros([ly.f, lv.f, e.f, e2.f], eq0))
        keep = use(proj(law(by_move(stable, k), M, x, y, j, lj, dj), 1), e)
        back = boole(iff(bit(j, x), xor(bit(j, y), mask(k, j, y))),
                   list(dict.fromkeys([bit(j, x), bit(j, y), mask(k, j, x), mask(k, j, y)])), here, keep)
        sym = gen(y, intro(e.f, intro_all([(j, M)], intro(dj.f, back))))
        return pack(supply, single, sym)
    plain = boole(iff(bit(j, x), xor(bit(j, x), mask(0, j, x))), [bit(j, x), mask(0, j, x)], never())
    unit = intro_all([(j, M)], intro(dj.f, plain))
    return gen(M, intro(dm.f, gen(x, pair(unit, pack(*(solve(k) for k in moves))))))


if __name__ == '__main__':
    certify(prove)
