"""One reusable product step. All output is in the primitive LK language."""
from common import *
import polynomial as P
import emit_lk, sys


def variables(i, n):
    return tuple(map(V, range(i, i + n)))


def square(a):
    return mul(a, a)


def code(a, u, v):
    return add(mul(a, u), v)


def positive_square(x, px):
    return L(pa(9, x), D.mul_l(px, px))


def product(m, b, x, y):
    i, j, k, l = variables(150, 4)
    body = conj(EQ(x, code(m, i, j)), EQ(y, code(b, k, l)), R(i, k), R(j, l))
    return Bex(i, m, Bex(j, m, Bex(k, b, Bex(l, b, body))))


def total(m, b, rel=R):
    x, z, y = variables(142, 3)
    return Ball(x, m, Bex(y, b, rel(x, y)))


def collision(m, b, rel=R):
    x, z, y = variables(142, 3)
    return Bex(x, m, Bex(z, m, Bex(y, b, conj(rel(x, y), rel(z, y), -EQ(x, z)))))


def ratio(d, m, b):
    return LE(mul(suc(d), b), mul(d, m))


def target(d, m, b, rel=R):
    return chain(LT(W.Z, b), ratio(d, m, b), total(m, b, rel), collision(m, b, rel))


def doubling():
    b = V(141)
    return A(b, chain(LT(W.Z, b), total(twice(b), b), collision(twice(b), b)))


def restrict():
    m, b, x, z, y = variables(140, 5)
    theorem = hyp(doubling())
    pb, slack, cover = map(hyp, [LT(W.Z, b), ratio(W.O, m, b), total(m, b)])
    le = P.adjust(slack, twice(b), m)
    hit = inst(cover, x, lt_le(hyp(LT(x, twice(b))), le))
    few = apply(at(theorem, b), pb, intro_all([(x, twice(b))], hit))

    def widen(lx, lz, ly, body):
        return intro_exists(collision(m, b), [(x, lt_le(lx, le)), (z, lt_le(lz, le)), (y, ly)], body)
    ans = wrap_ex(few, [x, z, y], widen)
    return intro(theorem.f, gens([m, b], intros([pb.f, slack.f, cover.f], ans)))


def numbers(d, m, b, pb, slack):
    """Multiply by b, bound 2mb by m²+b² and cancel the common d b²."""
    u = twice(d)
    m2, b2 = square(m), square(b)
    small = hyp(LT(m, b))
    a = P.scale(u, weak_lt(small))
    bad = P.adjust(le_le(slack, a), add(mul(u, b), b), mul(u, b))
    nondecrease = prove_by_contra(small.f, add_pos_left(mul(u, b), pb), bad)
    low = P.adjust(P.scale(b, slack), mul(suc(u), b2), mul(d, twice(mul(m, b))))
    high = P.scale(d, P.nonnegative(m, b))
    new = P.cancel(le_le(low, high), mul(suc(d), b2), mul(d, m2), mul(d, b2))
    return lt_le(pb, nondecrease), new


def coordinates(m, x, pm, lx, i, j, finish):
    """Read both coordinates of x<m² using the already proved division lemma."""

    def open_pair(_, lj, rep):
        lo, _ = D.under(m, x, pm, i, j, lj, rep)
        fail = le_le(D.times_l(pm, hyp(LE(m, i))), lo)
        li = prove_by_contra(LE(m, i), lx, fail)
        return finish(li, lj, rep)
    return wrap_ex(at(use(at(D.div, m), pm), x), [i, j], open_pair)


def square_total(m, b, pm, pb, cover):
    x = V(142)
    i, j, k, l = variables(160, 4)
    lx = hyp(LT(x, square(m)))

    def found(li, lj, rep):
        def second(lk, ik, ll, jl):
            y = code(b, k, l)
            high = D.under(b, y, pb, k, l, ll, refl(y))[1]
            ly = lt_le(high, D.times_l(pb, D.discard(k, b, lk)))
            witness = intro_exists(product(m, b, x, y), [(i, li), (j, lj), (k, lk), (l, ll)],
                               pack(rep, refl(y), ik, jl))
            return give(Bex(V(144), square(b), product(m, b, x, V(144))), y, ly, witness)
        return get(inst(cover, i, li), k, lambda *a: get(inst(cover, j, lj), l, lambda *v: second(*a, *v)))
    return intro_all([(x, square(m))], coordinates(m, x, pm, lx, i, j, found))


def identify(b, y, pb, k, l, c, e, ll, le, w1, w2):
    """Equality of the pair of hole codes forces both component equalities."""
    upper = D.compare(pb, k, c, *D.under(b, y, pb, k, l, ll, w1), *D.under(b, y, pb, c, e, le, w2))
    corrected = rw(flip(upper), lambda u: EQ(y, code(b, u, e)), w2)
    lower = cancel_left(trans(flip(w1), corrected), l, e)
    return upper, lower


def transfer(m, b, pb, repeated):
    x, z, y = variables(142, 3)
    i, j, k, l, u, v, c, e = variables(160, 8)
    old = collision(m, b)

    def unique(a, a1, h, la, la1, lh, r, r1):
        diff = hyp(-EQ(a, a1))
        clash = intro_exists(old, [(a, la), (a1, la1), (h, lh)], pack(r, r1, diff))
        return prove_by_contra(diff.f, clash, hyp(-old))

    def outer(lx, lz, ly, both):
        first, second, different = split(both, 3)

        def inside(li, lj, lk, ll, f, lu, lv, lc, le, g):
            w, x0, ik, jl = split(f, 4)
            t, y0, uc, ve = split(g, 4)
            high, low = identify(b, y, pb, k, l, c, e, ll, le, x0, y0)
            a = unique(i, u, k, li, lu, lk, ik, rw(flip(high), lambda h: R(u, h), uc))
            d = unique(j, v, l, lj, lv, ll, jl, rw(flip(low), lambda h: R(v, h), ve))
            same = combine(w, lift(a, lambda q: code(m, q, j)), lift(d, lambda q: code(m, u, q)), flip(t))
            return prove_by_contra(-old, same, different)
        return wrap_ex(first, [i, j, k, l], lambda *a: wrap_ex(second, [u, v, c, e], lambda *c: inside(*a, *c)))
    return wrap_ex(repeated, [x, z, y], outer)


def product_step():
    d, m, b = variables(139, 3)
    prev = hyp(target(d, square(m), square(b), lambda x, y: product(m, b, x, y)))
    hs = [LT(W.Z, b), ratio(twice(d), m, b), total(m, b)]
    pb, slack, cover = map(hyp, hs)
    pm, ratio2 = numbers(d, m, b, pb, slack)
    total2 = square_total(m, b, pm, pb, cover)
    repeated = apply(prev, positive_square(b, pb), ratio2, total2)
    conclusion = intros(hs, transfer(m, b, pb, repeated))
    assert conclusion.f == target(twice(d), m, b)
    return gens([d, m, b], intro(prev.f, conclusion))


def main():
    name = sys.argv[1]
    path = 'certs/' + name + '.lk'
    setup(path)
    P.init()
    pr = {'restrict': restrict, 'product_step': product_step}[name]()
    emit_lk.finish(path, pr)


if __name__ == '__main__':
    main()
