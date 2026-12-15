"""Multiplying masks adds their indices, whenever the product stays in range."""
from index_order import *


def next_pos(step, d, k, A0, lt, p):
    dd, lk, f = split(p, 3)
    b, r = split(law(step, d, lt, k, lk, dd, f))
    return pack(dbl(d, dd), b, r)


def compare_index(once, d, i, j, ld, p, q):
    _, li, f = split(p, 3)
    _, lj, g = split(q, 3)
    return law(once, d, under(ld), i, li, j, lj, f, g)


def at_mask(all0, d, dd, ld, i, fn):
    return get(law(all0, d, under(ld), dd), i, lambda li, p: fn(pack(dd, li, p)))


def prove():
    N, A0, t, x, k, i, j = vv(2175, 7)
    Z, O = W.Z, W.O
    hs = [LT(Z, A0), *numbering(N, A0)]
    pa0, unit, total, once, step = map(hyp, hs)

    def loc(i, d):
        return position(A0, i, d)

    def claim(t):
        return every([(x, suc(N)), (k, A0), (i, A0)], [loc(k, x), loc(i, t), LE(mul(x, t), N)], loc(add(k, i), mul(x, t)))

    def wrap(t, fn):
        a, b, g = map(hyp, [loc(k, x), loc(i, t), LE(mul(x, t), N)])
        data = fn(a, b, g)
        return intro_all([(x, suc(N)), (k, A0), (i, A0)], intros([a.f, b.f, g.f], data))

    def one(a, b, g):
        lo = le_le(D.factor(proj(proj(a, 0), 0), O), g)
        m = compare_index(once, O, Z, i, lo, pack(Y.dy_one(), pa0, unit), b)
        c = trans(flip(pa(1, k)), lift(m, lambda z: add(k, z)))
        return rw(flip(pa(10, x)), lambda d: loc(add(k, i), d), rw(c, lambda j: loc(j, x), a))

    def double(u, du, prior):
        def read(a, b, g):
            dx = proj(a, 0)
            goal = le_le(D.factor(proj(dx, 0), twice(u)), g)
            small = lt_le(add_pos_left(u, proj(du, 0)), goal)
            xu = mul(x, u)
            pos = product_positive(proj(dx, 0), proj(du, 0))
            short = lt_le(add_pos_left(xu, pos), left(pa(14, x, u, u), g))

            def take(prev):
                match = compare_index(once, twice(u), suc(j), i, goal, next_pos(step, u, j, A0, small, prev), b)
                old = law(prior, x, hyp(LT(x, suc(N))), k, hyp(LT(k, A0)), j, split(prev, 3)[1], a, prev, weak_lt(short))
                now = next_pos(step, xu, add(k, j), A0, short, old)
                new = trans(pa(2, k, j, O), lift(match, lambda z: add(k, z)))
                return rw(flip(pa(14, x, u, u)), lambda d: loc(add(k, i), d), rw(new, lambda w: loc(w, twice(xu)), now))
            return at_mask(total, u, du, weak_lt(small), j, take)
        return wrap(twice(u), read)
    out = dyadic(t, claim, wrap(O, one), double)
    return gens([N, A0], intros(hs, out))


if __name__ == '__main__':
    certify(prove)
