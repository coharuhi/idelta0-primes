"""A consecutive index on dyadic masks gives an order isomorphism on every initial interval."""
from number_masks import *


def position(A0, k, d, F=R):
    return conj(dy(d), LT(k, A0), F(k, d))


def layout(M, n, loc):
    k, l, i, j = vv(3055, 4)
    return [Ball(k, n, Bex(i, M, AND(dy(i), loc(k, i)))),
        every([(k, n), (i, M), (j, M)], [loc(k, i), loc(k, j)], EQ(i, j)),
        every([(k, n), (l, n), (i, M)], [loc(k, i), loc(l, i)], EQ(k, l))]


def prove():
    N, A0, t, k, d, i, e, j = vv(2165, 8)
    Z, O = W.Z, W.O
    hs = [LT(Z, A0), *numbering(N, A0)]
    pa0, unit, total, once, step = map(hyp, hs)

    def loc(k, d):
        return position(A0, k, d)

    def complete(t, k):
        return AND(Ball(i, k, Bex(d, t, loc(i, d))), every([(d, t), (i, A0)], [dy(d), R(i, d)], LT(i, k)))

    def claim(t):
        return IF(LE(t, N), Bex(k, A0, AND(R(k, t), complete(t, k))))

    def make(t, lk, p, full):
        k = D.data(lk)[0]
        return give(Bex(V(2168), A0, AND(R(V(2168), t), complete(t, V(2168)))), k, lk, pair(p, full))
    empty = intro_all([(i, Z)], absurd(hyp(LT(i, Z)), pa(5, i), Bex(d, O, loc(i, d))))
    dd = hyp(dy(d))
    none = absurd(hyp(LT(d, O)), use(pa(7, d), proj(dd, 0)), LT(i, Z))
    order = intro_all([(d, O), (i, A0)], intros([dd.f, R(i, d)], none))
    start = intro(LE(O, N), make(O, pa0, unit, pair(empty, order)))

    def advance(u, du, prior):
        le = hyp(LE(twice(u), N))
        small = lt_le(add_pos_left(u, proj(du, 0)), le)

        def read(lk, body):
            at0, info = split(body)
            full, compare = split(info)
            ok, next0 = split(law(step, u, small, k, lk, du, at0))

            def before(li):
                return get(inst(full, i, li), d, lambda ld, p: give(Bex(d, twice(u), loc(i, d)), d, lt_trans(ld, add_pos_left(u, proj(du, 0))), p))

            def last(eq):
                at1 = rw(flip(eq), lambda x: loc(x, u), pack(du, lk, at0))
                return give(Bex(d, twice(u), loc(i, d)), u, add_pos_left(u, proj(du, 0)), at1)
            each = intro_all([(i, suc(k))], with_le(last_le(hyp(LT(i, suc(k)))), before, last))
            ld, li, p = map(hyp, [LT(d, twice(u)), LT(i, A0), R(i, d)])
            bound = prove_by_contra(LT(u, d), ld, spacing(u, d, du, dd, hyp(LT(u, d))))

            def same(eq):
                match = law(once, u, under(weak_lt(small)), i, li, k, lk, rw(eq, lambda x: R(i, x), p), at0)
                return L(flip(match), at(D.gt, k))
            info = with_le(bound, lambda l: lt_trans(law(compare, d, l, i, li, dd, p), at(D.gt, k)), same)
            ordered = intro_all([(d, twice(u)), (i, A0)], intros([dd.f, p.f], info))
            return make(twice(u), ok, next0, pair(each, ordered))
        return intro(le.f, get(use(prior, weak_lt(small)), k, read))
    table = dyadic(t, claim, start, advance)
    lt0, pk = map(hyp, [LT(t, suc(N)), loc(k, t)])
    dt, lk, f = split(pk, 3)

    def all0(lj, data):
        clock, info = split(data)
        exact = law(once, t, lt0, j, lj, k, lk, clock, f)
        return rw(exact, lambda x: complete(t, x), info)
    info = get(law(table, t, dt, last_le(lt0)), j, all0)
    full = intro_all([(t, suc(N)), (k, A0)], intro(pk.f, info))
    d, i = vv(2173, 2)

    def smaller(d, e, i, j, ld, le, p, q, less):
        dd, li, pi = split(p, 3)
        _, lj, _ = split(q, 3)
        comp = proj(law(full, e, le, j, lj, q), 1)
        return law(comp, d, less, i, li, dd, pi)
    ld, le, pi, pj = map(hyp, [LT(d, suc(N)), LT(e, suc(N)), loc(i, d), loc(j, e)])
    idx = [(d, suc(N)), (e, suc(N)), (i, A0), (j, A0)]
    less = hyp(LT(d, e))
    forward = smaller(d, e, i, j, ld, le, pi, pj, less)
    late = hyp(LT(i, j))

    def same(eq):
        _, li, fi = split(pi, 3)
        _, lj, fj = split(pj, 3)
        equality = law(once, e, le, i, li, j, lj, rw(eq, lambda x: R(i, x), fi), fj)
        return reject(L(equality, late), LT(d, e))

    def after(lt):
        return absurd(late, weak_lt(smaller(e, d, j, i, le, ld, pj, pi, lt)), LT(d, e))
    back = tri(d, e, lambda s: s, same, after)
    order = intro_all(idx, intros([pi.f, pj.f], equiv(less.f, late.f, forward, back)))
    return gens([N, A0], intros(hs, pair(full, order)))


if __name__ == '__main__':
    certify(prove)
