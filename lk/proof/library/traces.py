"""Capped powers of two from the bad columns of a packed multiplier word."""
from field import *
import words as T, collisions, sys


def setup0(path):
    global n, B, L, J, cap, par, frame, F, K, H0, zero, one, pMax, spare, fit, wide, head, steps, li
    T.start(path)
    zero, one = W.Z, W.O
    n, B, L, J, cap = vv(1960, 5)
    F, K, H0 = T.B, T.K, T.Ht
    par = [H0, F, T.U, T.m, n, B, L, J, cap]
    pMax = hyp(LT(zero, L))
    spare = hyp(LT(L, cap))
    fit = hyp(LE(cap, F))
    wide = hyp(LE(B, F))
    head = hyp(LE(J, H0))
    frame = T.frame + [pMax.f, spare.f, fit.f, wide.f, head.f]
    li = lt_le(le_lt(use(pa(7, L), pMax), spare), fit)


def read(z, j, u):
    return W.sub(W.sub(W.sub(T.opread, V(8), z), V(9), j), V(5), u)


def write(z, lz, j, lj, u, lu):
    return many(T.upd, (j, lj), (z, lz), (u, lu))


def same(z, lz, j, lj, u, lu, v, lv, a, b):
    return apply(many(T.single, (z, lz), (j, lj), (u, lu), (v, lv)), a, b)


def keep(prev, j, lj, u, lu, tag):
    return use(many(prev, (j, lj), (u, lu)), tag)


def hit(i, x):
    return collisions.bad(n, B, suc(i), x)


def capped(y, v):
    return AND(IF(LE(y, L), EQ(v, y)), IF(LT(L, y), EQ(v, L)))


def relation(i, x, u, v):
    a = hit(i, x)
    return AND(IF(a, capped(twice(u), v)), IF(-a, EQ(v, u)))


def step(z, i, w, j):
    x, u, v = vv(2050, 3)
    return Bex(x, F, Bex(u, F, Bex(v, F, conj(T.read(z, j, x), read(w, j, u), read(w, suc(j), v),
                                                      relation(i, x, u, v)))))


def valid(z, i, w, j, y):
    k = V(2053)
    return conj(read(w, zero, one), Ball(k, j, step(z, i, w, k)), read(w, j, y), LE(y, L))


def active(z, j):
    return AND(LT(z, K), LT(j, suc(J)))


def cost(z, j, i, u):
    w = V(2054)
    return AND(IF(active(z, j), Bex(w, K, valid(z, i, w, j, u))), IF(-active(z, j), EQ(u, zero)))


def extract(p, g, w, fn):
    return get(use(proj(p, 0), g), w, lambda lw, h: fn(lw, *split(h, 4)))


def cost_true(z, j, i, w, lw, u, pr):
    return pair(intro(active(z, j), give(Bex(V(2054), K, valid(z, i, V(2054), j, u)), w, lw, pr)),
                 intro(-active(z, j), absurd(hyp(-active(z, j)), pair(hyp(LT(z, K)), hyp(LT(j, suc(J)))), EQ(u, zero))))


def capped_cases(i, x, u, ule, fn):
    mark = hit(i, x)

    def yes(p):
        def go(l):
            left = LE(twice(u), L)
            low = l.f == left
            v = twice(u) if low else L
            first = intro(left, refl(v) if low else absurd(l, hyp(left), EQ(v, twice(u))))
            last = intro(-left, absurd(l, hyp(-left), EQ(v, L)) if low else refl(v))
            exact = pair(intro(mark, pair(first, last)), intro(-mark, absurd(p, hyp(-mark), EQ(v, u))))
            return fn(v, exact, l if low else pa(15, L))
        return by_cases(LE(twice(u), L), go, go)

    def no(p):
        same0 = pair(intro(mark, absurd(p, hyp(mark), capped(twice(u), u))), intro(-mark, refl(u)))
        return fn(u, same0, ule)
    return by_cases(mark, yes, no)


def start_value(z, i, out):
    w = V(2060)
    k = V(2053)

    def found(lw, g):
        all_ = intro_all([(k, zero)], absurd(hyp(LT(k, zero)), pa(5, k), step(z, i, w, k)))
        return out(w, lw, pack(g, all_, g, use(pa(7, L), pMax)))
    return get(inst(T.seed, one, li), w, found)


def extend(z, i, w, lw, j, lj, u, g, x, lx, digit, fn, include_step=False):
    # Input tape z can be any tape for which the old trace is valid.
    first, past, last, ule = split(g, 4)
    dest, k = V(2061), V(2053)

    def take(v, rel, small):
        lv = lt_le(le_lt(small, spare), fit)

        def done(ld, res):
            value, prefix = split(res)
            root = keep(prefix, zero, at(D.zgt, j), one, li, first)
            before = keep(prefix, j, at(D.gt, j), u, lt_le(le_lt(ule, spare), fit), last)
            edge = intro_exists(step(z, i, dest, j), [(x, lx), (u, lt_le(le_lt(ule, spare), fit)), (v, lv)],
                       pack(digit, before, value, rel))

            def copy(lk):
                a, b, c = vv(2062, 3)

                def lift_(la, lb, lc, old):
                    at_, left0, right0, st = split(old, 4)
                    early = keep(prefix, k, lt_trans(lk, at(D.gt, j)), b, lb, left0)
                    late = keep(prefix, suc(k), add_lt(lk, one), c, lc, right0)
                    return intro_exists(step(z, i, dest, k), [(a, la), (b, lb), (c, lc)], pack(at_, early, late, st))
                return wrap_ex(inst(past, k, lk), [a, b, c], lift_)
            prior = copy(hyp(LT(k, j)))
            current = rw(flip(hyp(EQ(k, j))), lambda h: step(z, i, dest, h), edge)
            next_ = intro_all([(k, suc(j))], cases(use(at(D.last, k, j), hyp(LT(k, suc(j)))), prior, current))
            return fn(dest, ld, v, small, pack(root, next_, value, small), *([rel] if include_step else []))
        return get(write(w, lw, j, lj, v, lv), dest, done)
    return capped_cases(i, x, u, ule, take)


def build_total(z, j, i, u):
    lz = hyp(LT(z, K))
    w, x = vv(2065, 2)

    def ready(j):
        return Bex(u, cap, Bex(w, K, valid(z, i, w, j, u)))

    def claim(j):
        return IF(LT(j, suc(J)), ready(j))

    def exhibit(t, w0, lw, v, small, proof):
        return intro_exists(ready(t), [(v, le_lt(small, spare)), (w0, lw)], proof)
    initial = start_value(z, i, lambda w0, lw, g: exhibit(zero, w0, lw, one, use(pa(7, L), pMax), g))
    ls = hyp(LT(suc(j), suc(J)))
    lj = use(at(D.pred, j, J), ls)
    legal = lt_le(lj, head)
    prior = use(hyp(claim(j)), lt_trans(lj, at(D.gt, J)))

    def before(lu, lw, g):
        def append(lx, digit):
            return extend(z, i, w, lw, j, legal, u, g, x, lx, digit, lambda *a: exhibit(suc(j), *a))
        return get(T.nth(z, lz, j, legal), x, append)
    step0 = intro(ls.f, wrap_ex(prior, [u, w], before))
    loop = induction(j, claim(j), intro(LT(zero, suc(J)), initial), step0)
    goal = Bex(u, cap, cost(z, j, i, u))

    def yes(g):
        info = use(at(loop, j), proj(g, 1))

        def offer(lu, lw, trace):
            a = pair(intro(g.f, give(Bex(V(2054), K, valid(z, i, V(2054), j, u)), w, lw, trace)),
                     intro(-g.f, absurd(g, hyp(-g.f), EQ(u, zero))))
            return give(goal, u, lu, a)
        return cut(proj(g, 0), wrap_ex(info, [u, w], offer))

    def no(g):
        choice = Bex(V(2054), K, valid(z, i, V(2054), j, zero))
        return give(goal, zero, lt_trans(pMax, spare), pair(intro(-g.f, absurd(g, hyp(-g.f), choice)),
                                            intro(g.f, refl(zero))))
    return gens([z, j, i], by_cases(active(z, j), yes, no))


if __name__ == '__main__':
    setup0(sys.argv[1])
    W.finish(gens(par, intros(frame, build_total(*vv(1550, 3), V(1560)))))
