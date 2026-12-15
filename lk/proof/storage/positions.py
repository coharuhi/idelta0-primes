"""Flagged columns select distinct dyadic bit positions in the final table size."""
from bitappend import *
import collisions


def init(path):
    global Z, O, h, B, U, m, K, pars, n, Q, J, i, s, w, d, parameters, frame
    A.init0(path)
    Z, O, h, B, U, m, K, pars = A.Z, A.O, A.h, A.B, A.U, A.m, A.K, A.pars
    n, Q, J, i, s, w, d = vv(2460, 7)
    parameters = [*pars, n, Q, J, i, s, w, d]
    frame = [*T.frame, LE(J, h), LT(s, K), LT(w, K), LT(d, B), body(w, d)]


def bad(v):
    return collisions.bad(n, mul(n, Q), suc(i), v)


def flag(t):
    x = V(2468)
    return Bex(x, B, AND(T.read(s, t, x), bad(x)))


def slot(t, r):
    return AND(flag(t), read(w, t, r))


def update(v, r, b):
    return AND(IF(bad(v), EQ(b, twice(r))), IF(-bad(v), EQ(b, r)))


def tick(w, t):
    v, r, b = vv(2050, 3)
    return Bex(v, B, Bex(r, B, Bex(b, B, conj(T.read(s, t, v), read(w, t, r), read(w, suc(t), b), update(v, r, b)))))


def body(w, d):
    k = V(2111)
    return conj(read(w, Z, O), Ball(k, J, tick(w, k)), read(w, J, d))


def exact(d):
    t = V(2110)
    return Bex(t, K, body(t, d))


def prove():
    j, r, a, k, v, x, y, l, g = vv(2470, 9)
    *_, jh, ls, lw, ld, trace0 = map(hyp, frame)
    start, ticks, end = split(trace0, 3)

    def single(t, lt, x, lx, y, ly, p, q):
        return apply(many(T.single, (w, lw), (t, lt), (x, lx), (y, ly)), p, q)

    def earlier(t, val):
        return Ball(j, t, Ball(r, B, IF(slot(j, r), AND(Y.dy(r), LT(r, val)))))

    def statement(t):
        return IF(LE(t, J), Ball(a, B, IF(read(w, t, a), AND(Y.dy(a), earlier(t, a)))))

    def close(t, pr):
        return intro(LE(t, J), intro_all([(a, B)], intro(read(w, t, a), pr)))
    la = hyp(LT(a, B))
    main = hyp(read(w, Z, a))
    pm = le_lt(pa(5, h), hyp(LT(h, m)))
    lb = le_lt(use(pa(7, m), pm), H(flip(hyp(EQ(B, suc(m)))), at(D.gt, m)))
    eq = single(Z, at(D.zgt, h), O, lb, a, la, start, main)
    blank = intro_all([(j, Z), (r, B)], intro(slot(j, r), absurd(hyp(LT(j, Z)), pa(5, j), AND(Y.dy(r), LT(r, a)))))
    base = close(Z, pair(rw(eq, Y.dy, Y.dy_one()), blank))
    kj = lt_le(at(D.gt, k), hyp(LE(suc(k), J)))
    kh = lt_le(kj, jh)
    prior = use(hyp(statement(k)), weak_lt(kj))

    def advance(lv, lx, ly, record):
        arg, old, new, both = split(record, 4)
        dx, lower = split(use(inst(prior, x, lx), old))

        def yes(mark):
            t = use(proj(both, 0), mark)
            return pair(rw(flip(t), Y.dy, use(at(A.dbl, x), dx)), right(flip(t), D.in_sum(x, x)))

        def no(mark):
            t = use(proj(both, 1), mark)
            return pair(rw(flip(t), Y.dy, dx), same_le(flip(t)))
        dy, bound = split(by_cases(bad(v), yes, no))
        lr = hyp(LT(r, B))
        entry = hyp(slot(j, r))

        def keep(jk):
            dr, rx = split(use(many(lower, (j, jk), (r, lr)), entry))
            return pair(dr, lt_le(rx, bound))

        def fresh(e):
            mark, rd = split(rw(e, lambda t: slot(t, r), entry))

            def recover(lg, cell):
                sg, bg = split(cell)
                same = T.same(s, ls, k, kh, g, lg, v, lv, sg, arg)
                return rw(same, bad, bg)
            hit = get(mark, g, recover)
            twice0 = use(proj(both, 0), hit)
            inc = H(flip(twice0), add_pos_left(x, proj(dx, 0)))
            xr = single(k, lt_trans(kh, at(D.gt, h)), x, lx, r, lr, old, rd)
            return pair(rw(xr, Y.dy, dx), L(xr, inc))
        data = cases(use(at(D.last, j, k), hyp(LT(j, suc(k)))), keep(hyp(LT(j, k))), fresh(hyp(EQ(j, k))))
        proved = pair(dy, intro_all([(j, suc(k)), (r, B)], intro(entry.f, data)))
        eq = single(suc(k), add_lt(kh, O), y, ly, a, la, new, hyp(read(w, suc(k), a)))
        return rw(eq, lambda t: AND(Y.dy(t), earlier(suc(k), t)), proved)
    step = close(suc(k), wrap_ex(inst(ticks, k, kj), [v, x, y], advance))
    theorem = induction(k, statement(k), base, step)
    dy, all_ = split(use(inst(use(at(theorem, J), pa(15, J)), d, ld), end))
    j, k, r = vv(2480, 3)
    j0, k0 = hyp(LT(j, J)), hyp(LT(k, J))
    sj, sk = hyp(slot(j, r)), hyp(slot(k, r))
    lr = hyp(LT(r, B))

    def fail(t, lt, st, u, su, tu):
        prev = use(inst(use(at(theorem, t), weak_lt(lt)), r, lr), proj(st, 1))
        bad = proj(use(many(proj(prev, 1), (u, tu), (r, lr)), su), 1)
        return reject(bad, EQ(j, k))
    unique = tri(j, k, lambda p: fail(k, k0, sk, j, sj, p), lambda e: e, lambda p: fail(j, j0, sj, k, sk, p))
    result = intro_all([(j, J), (k, J), (r, B)], intros([sj.f, sk.f], unique))
    return gens(parameters, intros(frame, pack(dy, all_, result)))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())
