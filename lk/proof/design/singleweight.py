"""Unique capped weights. Initial value, upper bound and pointwise recurrence."""
from traces import *
import traces as A


def unique(z, j, i, u, v):
    a, b, k, h, w = vv(2070, 5)
    ru, rv = hyp(A.cost(z, j, i, u)), hyp(A.cost(z, j, i, v))
    lu, lv = hyp(LT(u, A.cap)), hyp(LT(v, A.cap))
    zero, one = W.Z, W.O
    K, F, Ht = A.K, A.F, A.H0

    def yes(g):
        lz, lj = split(g)

        def walk(la, fst, past, end, low):
            def other(lb, second, rest, last, upper):
                def state(k):
                    return Ball(h, F, Ball(w, F, chain(A.read(a, k, h), A.read(b, k, w), EQ(h, w))))

                def show0(k, pr):
                    return intro_all([(h, F), (w, F)], intros([A.read(a, k, h), A.read(b, k, w)], pr))
                lh, lw = hyp(LT(h, F)), hyp(LT(w, F))

                def view(t, lt, addr, limit, y, ly, x, lx, proof):
                    return A.same(t, lt, addr, limit, y, ly, x, lx, hyp(A.read(t, addr, y)), proof)
                l0 = at(D.zgt, Ht)
                first0 = trans(view(a, la, zero, l0, h, lh, one, A.li, fst),
                       flip(view(b, lb, zero, l0, w, lw, one, A.li, second)))

                def claim(k):
                    return IF(LT(k, suc(j)), state(k))
                initial = intro(LT(zero, suc(j)), show0(zero, first0))
                ls = hyp(LT(suc(k), suc(j)))
                lk = use(at(D.pred, k, j), ls)
                legal = lt_le(lk, le_le(D.from_succ(j, A.J, lj), A.head))
                next_ = add_lt(legal, one)
                old = use(hyp(claim(k)), lt_trans(lk, at(D.gt, j)))
                x, y, t, x1, y1, t1 = vv(2075, 6)

                def inspect(lx, ly, lt, p):
                    arg, src, dst, res = split(p, 4)

                    def inspect1(lx1, ly1, lt1, q):
                        arg1, src1, dst1, res1 = split(q, 4)
                        choice = T.same(z, lz, k, legal, x, lx, x1, lx1, arg, arg1)
                        earlier = apply(many(old, (y, ly), (y1, ly1)), src, src1)
                        right0 = rw(flip(choice), lambda f: A.relation(i, f, y1, t1), res1)
                        right0 = rw(flip(earlier), lambda f: A.relation(i, x, f, t1), right0)

                        def matched(flag):
                            left = use(proj(res, 0), flag)
                            right = use(proj(right0, 0), flag)

                            def agree(test):
                                q0 = 0 if test.f == LE(twice(y), A.L) else 1
                                return trans(use(proj(left, q0), test), flip(use(proj(right, q0), test)))
                            return by_cases(LE(twice(y), A.L), agree, agree)

                        def miss(flag):
                            return trans(use(proj(res, 1), flag), flip(use(proj(right0, 1), flag)))
                        eq = by_cases(A.hit(i, x), matched, miss)
                        return combine(view(a, la, suc(k), next_, h, lh, t, lt, dst), eq,
                                     flip(view(b, lb, suc(k), next_, w, lw, t1, lt1, dst1)))
                    return wrap_ex(inst(rest, k, lk), [x1, y1, t1], inspect1)
                advance = wrap_ex(inst(past, k, lk), [x, y, t], inspect)
                loop = induction(k, claim(k), initial, intro(ls.f, show0(suc(k), advance)))
                complete = use(at(loop, j), at(D.gt, j))
                return apply(many(complete, (u, lt_le(lu, A.fit)), (v, lt_le(lv, A.fit))), end, last)
            return A.extract(rv, g, b, other)
        return A.extract(ru, g, a, walk)

    def no(g):
        return trans(use(proj(ru, 1), g), flip(use(proj(rv, 1), g)))
    done = by_cases(A.active(z, j), yes, no)
    return gens([z, j, i], intro_all([(u, A.cap), (v, A.cap)], intros([ru.f, rv.f], done)))


def laws():
    z, j, i = vv(1550, 3)
    u, v = vv(1570, 2)
    s = V(1560)
    p = hyp(A.cost(z, j, i, u))

    def yes(g):
        return A.extract(p, g, V(2081), lambda l, a, b, c, d: d)

    def no(g):
        return left(flip(use(proj(p, 1), g)), pa(5, A.L))
    bound = by_cases(A.active(z, j), yes, no)
    bound = gens([z, j, i], intro_all([(u, A.cap)], intro(p.f, bound)))
    one = unique(z, j, i, u, v)
    total = build_total(z, j, i, s)
    return [total, bound, one]


if __name__ == '__main__':
    A.setup0(sys.argv[1])
    W.finish(gens(A.par, intros(A.frame, pack(*laws()))))
