"""The short binary place list for a large dyadic has at least 64 columns."""
from price import *


def prove():
    h, B, U, m = A.pars
    Z, O = A.Z, A.O
    N, J, w, j, k, r, y, v, t, q = vv(2690, 10)
    hero = hyp(Y.dy(N))
    nb = hyp(LT(N, B))
    nh = hyp(LE(N, h))
    lg = hyp(LT(rep(O, 64), N))
    src = apply(at(reuse.copy('advance'), *A.pars, O, N), *map(hyp, T.frame), pa(6), hero, L(flip(Y.one_l(N)), nb))
    _, _, linear, _, finish = split(src, 5)
    short = apply(at(finish, N, suc(N)), at(linear, N), nh, weak_lt(at(D.gt, N)))

    def have(lJ, p):
        small = le_le(D.from_succ(J, N, lJ), nh)
        seq0 = rw(Y.one_l(N), lambda v: seq(J, O, v), p)

        def take(lw, tape):
            first, ticks, end = split(tape, 3)

            def upper(k, q):
                return Ball(j, suc(k), IF(LE(j, J), Ball(r, B, IF(read(w, j, r), LE(r, q)))))

            def close(k, out):
                return intro_all([(j, suc(k))], intro(LE(j, J), intro_all([(r, B)], intro(read(w, j, r), out))))
            lr = hyp(LT(r, B))
            node = hyp(read(w, j, r))
            jj = hyp(LE(j, J))
            zero = D.anti(D.from_succ(j, Z, hyp(LT(j, suc(Z)))), pa(5, j))
            here = rw(zero, lambda s: read(w, s, r), node)
            Olt = le_lt(use(pa(7, N), proj(hero, 0)), nb)
            val = apply(many(T.single, (w, lw), (Z, at(D.zgt, h)), (r, lr), (O, Olt)), here, first)
            proof = close(Z, same_le(val))
            prev = hyp(upper(k, q))

            def more(lt):
                return le_le(use(inst(use(inst(prev, j, lt), jj), r, lr), node), D.in_sum(q, q))

            def added(eq):
                kj = lt_le(at(D.gt, k), left(eq, jj))
                kh = lt_le(kj, small)

                def got(ly, lv, rec):
                    old, new, both = split(rec, 3)
                    bound = use(inst(use(inst(prev, k, at(D.gt, k)), weak_lt(kj)), y, ly), old)
                    r0 = rw(eq, lambda a: read(w, a, r), node)
                    same = apply(many(T.single, (w, lw), (suc(k), add_lt(kh, O)), (v, lv), (r, lr)), new, r0)
                    return left(trans(flip(both), same), plus_bounds(bound, bound))
                return wrap_ex(inst(ticks, k, kj), [y, v], got)
            step = cases(use(at(D.last, j, suc(k)), hyp(LT(j, suc(suc(k))))), more(hyp(LT(j, suc(k)))), added(hyp(EQ(j, suc(k)))))
            step = gens([k, q], intro(prev.f, close(suc(k), step)))
            width = Z
            for z in range(64):
                proof = use(at(step, width, rep(O, z)), proof)
                width = suc(width)
            limit = rep(O, 6)
            le = hyp(LE(J, limit))
            bound = D.bounded_succ(right(P.identity_eq(limit, width), le))
            clash = use(inst(use(inst(proof, J, bound), pa(15, J)), N, nb), end)
            beyond = prove_by_contra(le.f, lg, clash)
            data = pack(beyond, small, tape)
            at_w = give(Bex(w, A.K, data.f), w, lw, data)
            return give(Bex(J, suc(N), at_w.f), J, lJ, at_w)
        return get(seq0, w, take)
    return gens([*A.pars, N], intros([*T.frame, hero.f, nb.f, nh.f, lg.f], get(short, J, have)))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(prove())
