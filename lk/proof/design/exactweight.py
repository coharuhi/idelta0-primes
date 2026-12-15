"""Small final weight forces every clipped doubling to have been exact."""
from singleweight import *


def event(z, i, w, j):
    x, u, v = vv(2050, 3)
    update = AND(IF(A.hit(i, x), EQ(v, twice(u))), IF(-A.hit(i, x), EQ(v, u)))
    return Bex(x, A.F, Bex(u, A.F, Bex(v, A.F, conj(T.read(z, j, x), A.read(w, j, u), A.read(w, suc(j), v),
                                                      update))))


def exact(z, i, y):
    w, k = vv(2110, 2)
    return Bex(w, A.K, conj(A.read(w, W.Z, W.O), Ball(k, A.J, event(z, i, w, k)), A.read(w, A.J, y)))


def build():
    z, i, y, w, j, k, a, x, u, v = vv(2112, 10)
    Z, O = W.Z, W.O
    J, F = A.J, A.F
    lz = hyp(LT(z, A.K))
    small = hyp(LT(y, A.L))
    source = hyp(A.cost(z, J, i, y))

    def got(lw, start, past, last, cap):
        def prefix(k0):
            t = V(2111)
            return Ball(t, k0, event(z, i, w, t))

        def inv(k0):
            return IF(LT(k0, suc(J)), Ball(a, A.L, IF(A.read(w, k0, a), prefix(k0))))
        t = V(2111)
        empty = gen(t, intro(LT(t, Z), absurd(hyp(LT(t, Z)), pa(5, t), event(z, i, w, t))))
        base = intro(LT(Z, suc(J)), intro_all([(a, A.L)], intro(A.read(w, Z, a), empty)))
        bound = hyp(LT(suc(k), suc(J)))
        lk = use(at(D.pred, k, J), bound)
        li = lt_le(lk, A.head)
        la = hyp(LT(a, A.L))
        here = hyp(A.read(w, suc(k), a))
        prior = use(hyp(inv(k)), lt_trans(lk, at(D.gt, J)))

        def move(lx, lu, lv, entry):
            arg, old, new, law = split(entry, 4)
            e = A.same(w, lw, suc(k), add_lt(li, O), v, lv, a, lt_le(lt_trans(la, A.spare), A.fit), new, here)
            narrow = L(flip(e), la)
            hit = A.hit(i, x)

            def yes(flag):
                part = use(proj(law, 0), flag)
                denied = use(proj(part, 1), hyp(LT(A.L, twice(u))))
                low = prove_by_contra(LT(A.L, twice(u)), L(denied, narrow), pa(15, A.L))
                return use(proj(part, 0), low)
            twice0 = yes(hyp(hit))
            once = use(proj(law, 1), hyp(-hit))
            q = decide0(hit, le_lt(D.in_sum(u, u), L(twice0, narrow)), L(once, narrow))
            res = use(inst(prior, u, q), old)
            good = pair(intro(hit, twice0), intro(-hit, once))
            edge = intro_exists(event(z, i, w, k), [(x, lx), (u, lu), (v, lv)], pack(arg, old, new, good))
            prev = inst(res, t, hyp(LT(t, k)))
            now = rw(flip(hyp(EQ(t, k))), lambda r: event(z, i, w, r), edge)
            return intro_all([(t, suc(k))], cases(use(at(D.last, t, k), hyp(LT(t, suc(k)))), prev, now))
        step0 = wrap_ex(inst(past, k, lk), [x, u, v], move)
        step0 = intro(bound.f, intro_all([(a, A.L)], intro(here.f, step0)))
        final = use(at(induction(k, inv(k), base, step0), J), at(D.gt, J))
        result = use(inst(final, y, small), last)
        return give(exact(z, i, y), w, lw, pack(start, result, last))
    result = A.extract(source, pair(lz, at(D.gt, J)), w, got)
    return gens(A.par, intros(A.frame, gens([z, i, y], intros([lz.f, small.f, source.f], result))))


def decide0(f, p, q):
    return by_cases(f, lambda _: p, lambda _: q)


if __name__ == '__main__':
    A.setup0(sys.argv[1])
    W.finish(build())
