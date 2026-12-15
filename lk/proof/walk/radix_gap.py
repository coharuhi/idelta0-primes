"""Small ranks are single valued. Distinct marked powers differ by at least the whole radix."""
from geometry import *
from domains import rank
from unpack_label import same


def prove():
    B, m, i, j, x, y, r, l, k, s, t = vv(2100, 11)
    Z, O = W.Z, W.O
    pm, base, px, py = map(hyp, [LT(Z, m), EQ(B, suc(m)), rank(B, m, i, x), rank(B, m, j, y)])
    dx, sx = split(px)
    dy0, sy = split(py)
    norm, adj, derive = setup_normal()

    def linear(x, l, tag):
        return cancel_left(combine(pa(3, l, x), tag, lift(lift(base, lambda z: mul(z, l)), lambda z: add(O, z)),
                    norm(add(O, mul(suc(m), l)), add(l, add(O, mul(m, l))))), x, add(O, mul(m, l)))

    def read(_, p, __, q):
        e, p0 = split(p)
        f, q0 = split(q)
        a, b = linear(x, l, e), linear(y, k, f)
        lt = hyp(LT(x, y))

        def gap0(_, hit):
            # r=y/x>1. 1 + m*k = r + m*(l*r), hence k >= l*r+1.
            h = combine(flip(b), flip(hit), lift(a, lambda v: mul(v, r)), norm(mul(add(O, mul(m, l)), r), add(r, mul(m, mul(l, r)))))
            lr = mul(l, r)
            up = prove_by_contra(LE(r, O), lt, right(pa(10, x), left(hit, P.scale(x, hyp(LE(r, O))))))
            small = le_lt(D.plus_l(O, P.scale(m, hyp(LE(k, lr)))), add_lt(up, mul(m, lr)))
            cmp = prove_by_contra(LE(k, lr), small, same_le(flip(h)))
            ge = derive(B, r, same_le(base), P.scale(m, D.discard(lr, k, cmp)), same_le(h))
            return right(hit, left(pa(12, x, B), P.scale(x, ge)))
        different = intro(lt.f, get(law(E0.divide(row.half), x, y, weak_lt(lt), dx, dy0), r, gap0))
        equal, li, lj = map(hyp, [EQ(x, y), LT(i, m), LT(j, m)])
        same0 = cancel_product(pm, cancel_left(combine(flip(a), equal, b), mul(m, l), mul(m, k)))

        def value(_, u, __, v):
            return same(m, l, pm, i, s, li, u, j, t, lj, trans(same0, v))[0]
        single = intros([equal.f, li.f, lj.f], get(p0, s, lambda *ar: get(q0, t, lambda *bs: value(*ar, *bs))))
        return pair(single, different)
    out = get(sx, l, lambda *ar: get(sy, k, lambda *bs: read(*ar, *bs)))
    return gens([B, m], intros([pm.f, base.f], gens([i, j, x, y], intros([px.f, py.f], out))))


if __name__ == '__main__':
    certify(prove)
