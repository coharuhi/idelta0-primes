"""Dyadic residues are exactly agreement on low bits."""
from geometry import *


def agrees(M, z, u):
    j = V(2450)
    return Ball(j, M, IF(dy(j), iff(bit(j, z), bit(j, u))))


def prove():
    M, z, u, v, d, k, q, r = vv(1913, 8)
    j = V(2450)
    dm = hyp(dy(M))
    pm = proj(dm, 0)
    div = E0.divide(row.half)
    cube = proj(law(previous('cube'), M, dm), 1)

    def forward(n):
        old = hyp(residue(M, z, n))
        dj, lj = hyp(dy(j)), hyp(LT(j, M))
        divides = law(div, twice(j), M, spacing(j, M, dj, dm, lj), dbl(j, dj), dm)
        pj = proj(dj, 0)

        def take(_, f, __, g, lq, lr, e):
            a = add(mul(k, d), q)
            exact = combine(f, lift(flip(g), lambda t: add(mul(t, d), n)),
                lift(e, lambda t: add(mul(mul(twice(j), k), d), t)),
                eq(add(mul(mul(twice(j), k), d), add(mul(twice(j), q), r)), add(mul(twice(j), a), r)))
            return join(value(j, a, z, exact, lr, pj), reflect(value(j, q, n, e, lr, pj)))
        data = get(old, d, lambda *ar: get(divides, k, lambda *bs:
            wrap_ex(law(D.div, twice(j), twice_pos(pj), n), [q, r], lambda *cs: take(*ar, *bs, *cs))))
        return intro(old.f, intro_all([(j, M)], intro(dj.f, data)))
    start = gen(u, forward(u))
    lu = hyp(LT(u, M))
    same = hyp(agrees(M, z, u))

    def choose0(ld, lv, e):
        given = give(residue(M, z, v), d, ld, e)
        low = law(start, v, given)
        dj, lj = hyp(dy(j)), hyp(LT(j, M))
        p = join(reflect(law(low, j, lj, dj)), law(same, j, lj, dj))
        hit = law(cube, v, lv, u, lu, intro_all([(j, M)], intro(dj.f, p)))
        return rw(hit, lambda i: residue(M, z, i), given)
    reverse = wrap_ex(law(D.div, M, pm, z), [d, v], choose0)
    return gens([M, z], intro(dm.f, pair(start, gen(u, intros([lu.f, same.f], reverse)))))


if __name__ == '__main__':
    certify(prove)
