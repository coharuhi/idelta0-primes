"""Common remainders are preserved by both operations used in a shear."""
from geometry import *
from polyrules import Calc, arities, X, M
from polydiv import put_qr


def prove(ring, residues):
    f, m, x, y, r, u, v, s, t, g, i, j, b, c = vv(1963, 14)
    hf = hyp(lead(f, m))
    avail, one, _, plus, shift = split(law(residues, f, m, hf), 5)
    ops, *facts = split(ring, 1 + len(arities))
    calc = Calc(ops, dict(zip(arities, facts)), 3230)
    # The canonical division x = f*0 + x.
    z = W.Z
    e = calc.eq(X(M(f, z), x), x)
    code = calc.finish(put_qr(calc, f, x, z, x, e))
    self0 = give(rem(f, x, x), z, twice_pos(at(D.zgt, x)), code)
    reflexive = gen(x, get(at(avail, x), i, lambda li, p: give(linked(f, m, x, x), i, li, pair(p, p))))
    rx = hyp(rem(f, x, r))
    lr = hyp(LT(r, m))
    reflect0 = gens([x, r], intros([lr.f, rx.f], give(linked(f, m, x, r), r, lr, pair(rx, rw0(self0, x, r)))))
    old = hyp(linked(f, m, x, y))

    def advance(_, both):
        a, b = split(both)

        def take(lj, p):
            def move(t, q):
                return law(shift, t, i, j, q, lj, p)
            return give(linked(f, m, twice(x), twice(y)), j, lj, pair(move(x, a), move(y, b)))
        return get(at(avail, twice(i)), j, take)
    step = gens([x, y], intro(old.f, get(old, i, advance)))
    other = hyp(linked(f, m, u, v))
    h1, h2 = map(hyp, [polyadd(x, u, s), polyadd(y, v, t)])

    def sums(li, p, lj, q):
        a, a1 = split(p)
        d, d1 = split(q)

        def take(_, value):
            lt0, g0 = split(law(plus, x, u, s, i, j, b, li, lj, a, d, h1, value))
            g1 = proj(law(plus, y, v, t, i, j, b, li, lj, a1, d1, h2, value), 1)
            return give(linked(f, m, s, t), b, lt0, pair(g0, g1))
        return get(op(ops, i, j)[0][0], b, take)
    result = get(old, i, lambda *ar: get(other, j, lambda *bs: sums(*ar, *bs)))
    add0 = gens([x, y, u, v, s, t], intros([old.f, other.f, h1.f, h2.f], result))

    def final(li, data):
        left, right = split(data)
        hit = law(one, x, i, r, li, lr, left, rx)
        return rw(hit, lambda u: rem(f, y, u), right)
    transfer = gens([x, y, r], intros([old.f, lr.f, rx.f], get(old, i, final)))
    return gens([f, m], intro(hf.f, pack(reflexive, reflect0, step, add0, transfer)))


def rw0(p, x, r):
    return at(gen(x, p), r)


if __name__ == '__main__':
    certify(prove)
