"""One power list identifies the ordinary positions with the dyadic slots."""
from bitappend import *


def prove():
    Z, O, h, B, U, m, K = A.Z, A.O, A.h, A.B, A.U, A.m, A.K
    w, J, d = vv(2580, 3)
    j, r, a, k, x, y = vv(2583, 6)
    frame = [*T.frame, LE(J, h), LT(w, K), LT(d, B), trace(w, J, O, d)]
    *_, jh, lw, ld, trace0 = map(hyp, frame)
    start, ticks, end = split(trace0, 3)

    def single(t, lt, x, lx, y, ly, p, q):
        return apply(many(T.single, (w, lw), (t, lt), (x, lx), (y, ly)), p, q)

    def earlier(t, val):
        return Ball(j, t, Ball(r, B, IF(read(w, j, r), AND(Y.dy(r), LT(r, val)))))

    def allbits(t, val):
        return Ball(r, val, IF(Y.dy(r), Bex(j, t, read(w, j, r))))

    def good(t, val):
        return conj(Y.dy(val), earlier(t, val), allbits(t, val))

    def statement(t):
        return IF(LE(t, J), Ball(a, B, IF(read(w, t, a), good(t, a))))

    def close(t, pr):
        return intro(LE(t, J), intro_all([(a, B)], intro(read(w, t, a), pr)))
    la = hyp(LT(a, B))
    main = hyp(read(w, Z, a))
    pm = le_lt(pa(5, h), hyp(LT(h, m)))
    lb = le_lt(use(pa(7, m), pm), H(flip(hyp(EQ(B, suc(m)))), at(D.gt, m)))
    eq = single(Z, at(D.zgt, h), O, lb, a, la, start, main)
    blank = intro_all([(j, Z), (r, B)], intro(read(w, j, r), absurd(hyp(LT(j, Z)), pa(5, j), AND(Y.dy(r), LT(r, O)))))
    dr = hyp(Y.dy(r))
    miss = absurd(hyp(LT(r, O)), use(pa(7, r), proj(dr, 0)), Bex(j, Z, read(w, j, r)))
    empty = intro_all([(r, O)], intro(dr.f, miss))
    base = close(Z, rw(eq, lambda v: good(Z, v), pack(Y.dy_one(), blank, empty)))
    kj = lt_le(at(D.gt, k), hyp(LE(suc(k), J)))
    kh = lt_le(kj, jh)
    prior = use(hyp(statement(k)), weak_lt(kj))

    def advance(lx, ly, record):
        old, new, twice0 = split(record, 3)
        dx, lower, onto = split(use(inst(prior, x, lx), old), 3)
        dy = rw(flip(twice0), Y.dy, use(at(A.dbl, x), dx))
        inc = H(flip(twice0), add_pos_left(x, proj(dx, 0)))
        lr = hyp(LT(r, B))
        entry = hyp(read(w, j, r))

        def keep(jk):
            dr, rx = split(use(many(lower, (j, jk), (r, lr)), entry))
            return pair(dr, lt_trans(rx, inc))

        def fresh(e):
            rd = rw(e, lambda t: read(w, t, r), entry)
            xr = single(k, lt_trans(kh, at(D.gt, h)), x, lx, r, lr, old, rd)
            return pair(rw(xr, Y.dy, dx), L(xr, inc))
        data = cases(use(at(D.last, j, k), hyp(LT(j, suc(k)))), keep(hyp(LT(j, k))), fresh(hyp(EQ(j, k))))
        target = Bex(j, suc(k), read(w, j, r))

        def small(lt):
            return get(use(inst(onto, r, lt), dr), j, lambda lj, rr: give(target, j, lt_trans(lj, at(D.gt, k)), rr))

        def same(e):
            return give(target, k, at(D.gt, k), rw(flip(e), lambda v: read(w, k, v), old))

        def large(lt):
            span = apply(at(A.spacing, x, r), dx, dr, lt)
            return absurd(hyp(LT(r, y)), left(flip(twice0), span), target)
        seen = intro_all([(r, y)], intro(dr.f, tri(r, x, small, same, large)))
        proved = pack(dy, intro_all([(j, suc(k)), (r, B)], intro(entry.f, data)), seen)
        eq = single(suc(k), add_lt(kh, O), y, ly, a, la, new, hyp(read(w, suc(k), a)))
        return rw(eq, lambda t: good(suc(k), t), proved)
    step = close(suc(k), wrap_ex(inst(ticks, k, kj), [x, y], advance))
    theorem = induction(k, statement(k), base, step)
    dy, all_, onto = split(use(inst(use(at(theorem, J), pa(15, J)), d, ld), end), 3)
    j, k, r = vv(2590, 3)
    j0, k0 = hyp(LT(j, J)), hyp(LT(k, J))
    sj, sk = hyp(read(w, j, r)), hyp(read(w, k, r))
    lr = hyp(LT(r, B))

    def fail(t, lt, st, u, su, tu):
        prev = use(inst(use(at(theorem, t), weak_lt(lt)), r, lr), st)
        bad = proj(use(many(proj(proj(prev, 1), 0), (u, tu), (r, lr)), su), 1)
        return reject(bad, EQ(j, k))
    unique = tri(j, k, lambda p: fail(k, k0, sk, j, sj, p), lambda e: e, lambda p: fail(j, j0, sj, k, sk, p))
    result = intro_all([(j, J), (k, J), (r, B)], intros([sj.f, sk.f], unique))

    def some(lr, p):
        d0, small = split(use(many(all_, (j, j0), (r, lr)), p))
        return give(Bex(r, d, AND(Y.dy(r), read(w, j, r))), r, small, pair(d0, p))
    total = intro_all([(j, J)], get(many(T.total, (w, lw), (j, lt_trans(lt_le(j0, jh), at(D.gt, h)))), r, some))
    return gens([*A.pars, w, J, d], intros(frame, pack(dy, all_, onto, result, total)))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(prove())
