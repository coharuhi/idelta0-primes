"""Append one high bit, with exact preservation below it."""
from doublinglist import *
import doublinglist as A, bitdiff as Bi, reuse
bit = Bi.bit
iff = Bi.same


def equiv(a, b, p, q):
    assert (p.f, q.f) == (b, a)
    return pair(intro(a, p), intro(b, q))


def both_true(p, q):
    return equiv(p.f, q.f, q, p)


def both_false(p, q):
    a, b = -p.f, -q.f
    return equiv(a, b, absurd(hyp(a), p, b), absurd(hyp(b), q, a))


def combine_iff(p, q):
    a, b = split(p)
    c, d = split(q)
    x, y = [-W.expr[m.f][1] for m in (a, d)]
    return equiv(x, y, use(c, use(a, hyp(x))), use(b, use(d, hyp(y))))


def reflect(p):
    a, b = split(p)
    return pair(b, a)


def value(k, q, x, eq, rem, pk):
    # bit(k,x) iff the remainder modulo 2k is at least k.
    r = D.data(rem)[0]
    interval = pair(*D.under(twice(k), x, twice_pos(pk), q, r, rem, eq))

    def yes(lt):
        low = L(flip(eq), D.add_l(mul(twice(k), q), lt))
        proof = cut(low, Bi.lower(k, q, x, interval, pk))
        return both_false(proof, lt)

    def no(ge):
        low = right(flip(eq), D.plus_l(mul(twice(k), q), ge))
        proof = cut(low, Bi.upper(k, q, x, interval, pk))
        return both_true(proof, ge)
    return by_cases(LT(r, k), yes, no)


def prove():
    Z, O = A.Z, A.O
    k, j, c, t, p, r = vv(2440, 6)
    dk = hyp(Y.dy(k))
    pk = proj(dk, 0)
    x = add(c, k)
    lc = hyp(LT(c, k))

    def at0(y, lt):
        e = flip(Y.zero_l(y))
        return value(k, Z, y, trans(e, lift(flip(pa(9, twice(k))), lambda a: add(a, y))), lt, pk)
    blank = prove_by_contra(bit(k, c), lc, use(proj(at0(c, lt_trans(lc, add_pos_left(k, pk))), 0), hyp(bit(k, c))))
    full = H(refl(twice(k)), add_lt(lc, k))
    placed = use(proj(at0(x, full), 1), right(pa(3, k, c), D.in_sum(k, c)))
    dj = hyp(Y.dy(j))
    small = hyp(LT(j, k))
    bound = apply(at(A.spacing, j, k), dj, dk, small)
    div = apply(at(E0.divide(row.half), twice(j), k), bound, use(at(A.dbl, j), dj), dk)
    pj = proj(dj, 0)

    def shift(lt, law):
        def work(lp, lr, e):
            other = combine(lift(e, lambda a: add(a, k)), lift(flip(law), lambda b: add(add(mul(twice(j), p), r), b)),
                 P.identity_eq(add(add(mul(twice(j), p), r), mul(twice(j), t)), add(mul(twice(j), add(p, t)), r)))
            old = value(j, p, c, e, lr, pj)
            new = value(j, add(p, t), x, other, lr, pj)
            return combine_iff(old, reflect(new))
        return wrap_ex(at(use(at(D.div, twice(j)), twice_pos(pj)), c), [p, r], work)
    preserve = intro_all([(j, k)], intro(dj.f, get(div, t, shift)))
    return gens([k, c], intros([dk.f, lc.f], pack(blank, placed, full, preserve)))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(prove())
