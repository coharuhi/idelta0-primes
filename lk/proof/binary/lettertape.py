"""Append and remove the final symbol and state of a single walk word."""
from lettertest import *


def place(K, i, v):
    return clock(K, i).at(v)


def frame(K, D0, T):
    O = W.O
    d, x = vv(3653, 2)
    r, v, w = vv(3621, 3)
    return [LT(O, K), dy(K), dy(D0), place(K, O, O),
        Ball(d, suc(D0), IF(dy(d), Bex(v, suc(T), place(K, d, v)))),
        gens0([r, v, w], [place(K, r, v), place(K, r, w)], EQ(v, w)),
        gens0([d, x], [LT(d, D0), dy(d), place(K, d, x)], AND(LE(mul(K, x), T), place(K, twice(d), mul(K, x))))]


def gens0(items, hs, f):
    f = chain(*hs, f)
    for i in reversed(items):
        f = W.A(i, f)
    return f


def local(K, D0, T, d, w, h, s, i, v, F=letter):
    return AND(IF(EQ(i, d), floor0(v, h, s)), IF(LT(i, d), tests(K, D0, T, i, v, w, h, F)))


def tape(K, D0, T, d, w, h, s, F=letter):
    i, v = vv(3675, 2)
    return every([(i, suc(d)), (v, suc(T))], [dy(i), place(K, i, v)], local(K, D0, T, d, w, h, s, i, v, F))


def at_index(proof, i, v, di, li, lv, pos):
    return apply(many(proof, (i, li), (v, lv)), di, pos)


def point1(unit, total, unique, dn):
    def first(lv, p):
        return under(left(law(unique, W.O, v, W.O, p, unit), last_le(lv)))
    v = V(3677)
    return get(use(inst(total, W.O, under(use(pa(7, D.data(proj(dn, 0))[1]), proj(dn, 0)))), Y.dy_one()), v, first)


def prove():
    K, D0, T, d, w, r, x, s, l, y, j, k = vv(3678, 12)
    Z, O = W.Z, W.O
    B = num(16)
    W0, H0 = bounds(K, D0, T)
    h = ap(K, r, x)
    w1, h1 = ap(B, w, l), ap(K, h, y)
    fs = frame(K, D0, T)
    high, dk, dn, unit, total, one, grow = map(hyp, fs)
    pk = proj(dk, 0)
    hs = [LT(d, D0), dy(d), LT(w, W0), LT(r, H0), LT(x, K), LT(l, B), LT(y, K)]
    ld, dd, lw, lr, lx, ll, ly = map(hyp, hs)
    pd = proj(dd, 0)
    step, last = split(law(previous('lettertest'), K, D0, T, w, r, x, l, y, pk, lw, lr, lx, ll, ly))
    floors = split(law(previous('radix_cut'), K, h, y, pk, ly), 3)[1]
    old = hyp(tape(K, D0, T, d, w, h, s))
    new = hyp(tape(K, D0, T, twice(d), w1, h1, s))
    i, v = vv(3675, 2)

    def loc(i, v, rev):
        return local(K, D0, T, d, w, h, s, i, v) if rev else local(K, D0, T, twice(d), w1, h1, s, i, v)

    def transfer(j, k, p, rev):
        top, middle = split(p)
        n, u, t = (j, k, d) if rev else (twice(j), mul(K, k), twice(d))
        a, b = hyp(EQ(n, t)), hyp(LT(n, t))
        e = lift(a, twice) if rev else Y.eq_twice(a)
        lt = twice_lt(b) if rev else prove_by_contra(LE(d, j), b, plus_bounds(hyp(LE(d, j)), hyp(LE(d, j))))
        result = pair(intro(a.f, use(proj(at(floors, k, s), rev), use(top, e))),
                    intro(b.f, use(proj(at(step, j, k), rev), use(middle, lt))))
        assert result.f == loc(n, u, rev)
        return result
    di, pt, lv = map(hyp, [dy(i), place(K, i, v), LT(v, suc(T))])
    li = hyp(LT(i, suc(twice(d))))
    hit = hyp(letter(l, x, y))
    lt1 = le_lt(use(pa(7, d), pd), add_pos_left(d, pd))

    def initial(e):
        v1 = law(one, O, v, O, rw(flip(e), lambda z: place(K, z, v), pt), unit)
        invalid = L(hyp(EQ(O, twice(d))), lt1)
        here = pair(intro(EQ(O, twice(d)), reject(invalid, floor0(O, h1, s))),
                  intro(lt1.f, use(proj(last, 1), hit)))
        return rw(e, lambda u: loc(u, v, False), rw(flip(v1), lambda u: loc(O, u, False), here))

    def later(ex, dj):
        low = Y.halve_le(left(flip(ex), last_le(li)))

        def prior(lk, pk0):
            p = at_index(old, j, k, dj, under(low), lk, pk0)
            q = transfer(j, k, p, False)
            next0 = proj(law(grow, j, k, le_lt(low, ld), dj, pk0), 1)
            match = law(one, i, mul(K, k), v, rw(ex, lambda t: place(K, t, mul(K, k)), next0), pt)
            return rw(match, lambda z: loc(i, z, False), rw(ex, lambda t: loc(t, mul(K, k), False), q))
        return get(use(inst(total, j, le_lt(low, lt_trans(ld, max0(D0)))), dj), k, prior)

    def close(end, result):
        return intro_all([(i, suc(end)), (v, suc(T))], intros([di.f, pt.f], result))
    ahead = intros([old.f, hit.f], close(twice(d), half_or_one(i, di, j, initial, later)))
    low = last_le(hyp(LT(i, suc(d))))
    fit, next0 = split(law(grow, i, v, le_lt(low, ld), di, pt))
    above = at_index(new, twice(i), mul(K, v), dbl(i, di), under(plus_bounds(low, low)), under(fit), next0)
    prior = close(d, transfer(i, v, above, True))
    here = at_index(new, O, O, Y.dy_one(), lt_trans(lt1, max0(twice(d))), point1(unit, total, one, dn), unit)
    first = use(proj(last, 0), use(proj(here, 1), lt1))
    back = intro(new.f, pair(prior, first))
    return gens([K, D0, T], intros(fs, gens([d, w, r, x, s, l, y], intros(hs, pair(ahead, back)))))


if __name__ == '__main__':
    main(prove)
