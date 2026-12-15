"""Stop at a common rank for q and the label radix q^65536."""
from raised import *


def level_data(b, h):
    J, Q = vv(1073, 2)
    q = radix(up(h))
    K = rep(q, 16)
    return Bex(J, q, Bex(Q, suc(b), conj(LE(twice(Q), b), LT(b, mul(Q, twice(q))),
             endrank(q, J, Q), endrank(K, J, rep(Q, 16)))))


def prove():
    b, h, M, J, Q, j, x = vv(1070, 7)
    N = up(h)
    m = suc(N)
    q = radix(N)
    K = rep(q, 16)
    Z, O = W.Z, W.O
    eq, adj, derive = setup_normal([K])
    raw = level_data(b, h)
    hs = [LT(O, b), smooth.dy(q), stop(b, h)]
    big, dy, last = map(hyp, hs)
    pq = proj(dy, 0)
    qK = grow_le(pq, 16)
    prod = smooth.products()
    dK = grow_dy(prod, dy, 16)
    adv = reuse.copy('advance_rank')
    pm = at(D.zgt, N)
    first, step = split(apply(at(adv, q, m), pm, refl(q), dy))

    def run(M, relation):
        base = flip(trans(pa(3, M, O), relation))
        before = derive(m, M, qK, same_le(base))
        pk = lt_le(pm, before)
        second, grow = split(apply(at(adv, K, M), pk, base, dK))

        def present(j, x):
            return conj(LE(twice(x), b), rank(q, m, j, x), rank(K, M, j, rep(x, 16)))

        def live(j):
            return Bex(x, suc(b), present(j, x))

        def inv(j):
            return IF(LE(j, N), OR(raw, live(j)))
        one = refl(O)
        for _ in range(16):
            one = trans(lift(one, square), pa(10, O))
        i0 = rw(flip(one), lambda t: rank(K, M, Z, t), second)
        seed = give(live(Z), O, lt_trans(big, at(D.gt, b)), pack(D.discard(O, b, big), first, i0))
        start = intro(LE(Z, N), either(seed, raw, True))
        more = hyp(LE(suc(j), N))
        lj = lt_le(at(D.gt, j), more)
        old = use(hyp(inv(j)), weak_lt(lj))

        def step0(lx, body):
            low, a, c = split(body, 3)

            def finish(lt):
                lm = lt_trans(lj, at(D.gt, N))
                q0 = give(endrank(q, j, x), m, at(D.gt, m), pack(lm, refl(q), dy, a))
                k0 = give(endrank(K, j, rep(x, 16)), M, H(flip(base), at(D.gt, M)), pack(lt_le(lm, before), base, dK, c))
                out = intro_exists(raw, [(j, lt_trans(lm, at(D.gt, m))), (x, lx)], pack(low, lt, q0, k0))
                return either(out, live(suc(j)), False)

            def go(le):
                nx = mul(q, x)
                small = adj(le, twice(nx), b)
                first0 = use(at(step, j, x), a)
                next0 = use(at(grow, j, rep(x, 16)), c)
                next0 = rw(flip(grow_product(q, x, 16, eq)), lambda v: rank(K, M, suc(j), v), next0)
                bound = D.bounded_succ(le_le(D.in_sum(nx, nx), small))
                return either(give(live(suc(j)), nx, bound, pack(small, first0, next0)), raw, True)
            return by_cases(LT(b, mul(x, twice(q))), finish, go)
        done = cases(old, either(hyp(raw), live(suc(j)), False), get(hyp(live(j)), x, step0))
        nxt = intro(more.f, done)
        end = use(at(induction(j, inv(j), start, nxt), N), pa(15, N))

        def bad(lx, data):
            return absurd(inst(last, x, lx), split(data, 3)[1], raw)
        return cases(end, hyp(raw), get(hyp(live(N)), x, bad))
    result = smooth.gap_le(O, K, M, le_le(use(pa(7, q), pq), qK), run)
    return gens([b, h], intros(hs, result))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
