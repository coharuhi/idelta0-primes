"""List of dyadic endpoints, and a one-digit extension up to any dyadic ceiling."""
from field import *
import words as T, smooth as Y, descend as E0, row, sys


def init0(path):
    global Z, O, h, B, U, m, K, pars, spacing, dbl
    T.start(path)
    Z, O, h, B, U, m, K = T.Z, T.O, T.Ht, T.B, T.U, T.m, T.K
    pars = [h, B, U, m]
    Y.Z, Y.O, Y.two = Z, O, twice(O)
    Y.a, Y.c, Y.k, Y.l, Y.z, Y.q, Y.f = vv(240, 7)
    E0.Z, E0.O, E0.q = Z, O, Y.q
    E0.t, E0.u, E0.x, E0.y, E0.h, E0.s, E0.j, E0.lim = vv(270, 8)
    row.Z, row.O, row.half = Z, O, Y.dy_half()
    spacing = row.spacing()
    dbl = Y.dy_double()


def read(z, k, v):
    return W.sub(W.sub(W.sub(T.opread, V(8), z), V(9), k), V(5), v)


def transition(w, k):
    x, y = vv(2155, 2)
    return Bex(x, B, Bex(y, B, conj(read(w, k, x), read(w, suc(k), y), EQ(y, twice(x)))))


def trace(w, j, n, v):
    k = V(2157)
    return conj(read(w, Z, n), Ball(k, j, transition(w, k)), read(w, j, v))


def seq(j, n, v):
    w = V(2310)
    return Bex(w, K, trace(w, j, n, v))


def first(n, ln):
    w, k = V(2311), V(2157)

    def take(lw, g):
        all_ = intro_all([(k, Z)], absurd(hyp(LT(k, Z)), pa(5, k), transition(w, k)))
        return give(seq(Z, n, n), w, lw, pack(g, all_, g))
    return get(inst(T.seed, n, ln), w, take)


def append(j, n, v, lj, lv, l2, p):
    w, f, x, y = vv(2311, 4)
    k = V(2157)

    def load(lw, g):
        start, old, end = split(g, 3)

        def store(lf, data):
            here, pref = split(data)

            def keep(t, lt, r, lr, mem):
                return use(many(pref, (t, lt), (r, lr)), mem)
            root = keep(Z, at(D.zgt, j), n, hyp(LT(n, B)), start)
            src = keep(j, at(D.gt, j), v, lv, end)
            new = intro_exists(transition(f, j), [(v, lv), (twice(v), l2)], pack(src, here, refl(twice(v))))
            prior = hyp(LT(k, j))

            def copy(lx, ly, node):
                a, b, e = split(node, 3)
                pin = keep(k, lt_trans(prior, at(D.gt, j)), x, lx, a)
                pout = keep(suc(k), add_lt(prior, O), y, ly, b)
                return intro_exists(transition(f, k), [(x, lx), (y, ly)], pack(pin, pout, e))
            earlier = wrap_ex(inst(old, k, prior), [x, y], copy)
            last = rw(flip(hyp(EQ(k, j))), lambda t: transition(f, t), new)
            steps = intro_all([(k, suc(j))], cases(use(at(D.last, k, j), hyp(LT(k, suc(j)))), earlier, last))
            return give(seq(suc(j), n, twice(v)), f, lf, pack(root, steps, here))
        return get(T.store(w, lw, j, lj, twice(v), l2), f, store)
    return get(p, w, load)


def build():
    n, N, i, j, z, v, t = vv(2320, 7)
    pn = hyp(LT(Z, n))
    dn = hyp(Y.dy(N))
    fit = hyp(LT(mul(n, N), B))
    ln = le_lt(right(pa(12, N, n), D.factor(proj(dn, 0), n)), fit)

    def point(a, y):
        return Bex(j, suc(a), Bex(z, suc(N),
                     conj(Y.dy(z), LE(z, N), seq(j, n, mul(n, z)), OR(EQ(z, N), LE(y, z)))))

    def start():
        law = rw(flip(pa(10, n)), lambda u: seq(Z, n, u), first(n, ln))
        return pack(Y.dy_one(), use(pa(7, N), proj(dn, 0)), law)
    state0 = start()

    def basis():
        price = OR(EQ(O, N), LE(O, O))
        ok = Fact(price, frozenset(), line('or', line('w', pa(15, O).n, EQ(O, N)), EQ(O, N), LE(O, O)))
        return intro_exists(point(Z, O), [(Z, at(D.gt, Z)), (O, D.bounded_succ(proj(proj(state0, 1), 0)))],
                              pack(*split(state0, 3), ok))
    one = basis()
    # Point(i,z) is monotone in the number of allowed steps.
    def larger(z0, eq0, le0, seq0, done, lj, lz, yy):
        return intro_exists(point(suc(i), yy), [(j, lt_trans(lj, at(D.gt, suc(i)))), (z0, lz)],
                            pack(eq0, le0, seq0, done))

    def advance():
        prior = hyp(point(i, v))
        tall = hyp(LT(i, h))

        def take(lj, lz, data):
            dy, small, tr, paid = split(data, 4)

            def finished(e):
                same = OR(EQ(z, N), LE(twice(v), z))
                ok = Fact(same, e.ctx, line('or', line('w', e.n, LE(twice(v), z)), e.f, LE(twice(v), z)))
                return larger(z, dy, small, tr, ok, lj, lz, twice(v))

            def grow(le):
                def iterate(strict):
                    under = apply(at(spacing, z, N), dy, dn, strict)
                    limit = use(at(dbl, z), dy)
                    left = le_lt(D.times_l(pn, small), fit)
                    right = le_lt(D.times_l(pn, under), fit)
                    lj0 = le_lt(D.from_succ(j, i, lj), tall)
                    fresh = cut(ln, append(j, n, mul(n, z), lj0, left, L(pa(14, n, z, z), right), tr))
                    fresh = rw(flip(pa(14, n, z, z)), lambda u: seq(suc(j), n, u), fresh)
                    bigger = plus_bounds(le, le)
                    ok = Fact(OR(EQ(twice(z), N), bigger.f), bigger.ctx,
                          line('or', line('w', bigger.n, EQ(twice(z), N)), EQ(twice(z), N), bigger.f))
                    return intro_exists(point(suc(i), twice(v)), [(suc(j), add_lt(lj, O)),
                          (twice(z), D.bounded_succ(under))], pack(limit, under, fresh, ok))
                return with_le(small, iterate, finished)
            return cases(paid, finished(hyp(EQ(z, N))), grow(hyp(LE(v, z))))
        out = wrap_ex(prior, [j, z], take)
        return gens([i, v], intros([tall.f, prior.f], out))
    return gens([*pars, n, N], intros([*T.frame, pn.f, dn.f, fit.f], pair(one, advance())))


if __name__ == '__main__':
    init0(sys.argv[1])
    W.finish(build())
