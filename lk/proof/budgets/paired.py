"""One common count of doublings for the design and its exact budget."""
from advance import *
import span
import advance as A


def setup1(path):
    global Z, O, h, B, U, m, K, pars, N, y, one, firstlim, secondlim, base, advance1, src, g, J, ms
    init1(path)
    Z, O, h, B, U, m, K, pars = A.Z, A.O, A.h, A.B, A.U, A.m, A.K, A.pars
    N, y, g, J = vv(2360, 4)
    one = pa(6)
    src = at(reuse.copy('advance'), *pars, O)
    base = [*T.frame, Y.dy(y), LT(y, B), Y.dy(N), LT(N, B)]

    def open_up(v, l):
        q = apply(at(src, v), *map(hyp, T.frame), one, hyp(Y.dy(v)), L(flip(Y.one_l(v)), hyp(l)))
        return split(q, 5)
    firstlim = open_up(y, base[5])
    secondlim = open_up(N, base[7])
    ms = O
    for _ in range(20):
        ms = twice(ms)


def walk(g, y, sg, gh, yB, base, step, F):
    # For every digit r at k<=g, F(k,r). The terminal guard r<=y permits
    # scaling without proving bounds on unrelated digits.
    w, k, r, x, z = vv(2370, 5)

    def unique(w, lw, t, lt, x, lx, z, lz, px, pz):
        return apply(many(T.single, (w, lw), (t, lt), (x, lx), (z, lz)), px, pz)

    def take(lw, trace0):
        first, changes, last = split(trace0, 3)

        def I(t):
            return IF(LE(t, g), Ball(r, B, chain(read(w, t, r), LE(r, y), F(t, r))))

        def giveall(t, p):
            return intro(LE(t, g), gen(r, intros([LT(r, B), read(w, t, r), LE(r, y)], p)))
        root = unique(w, lw, Z, at(D.zgt, h), O, le_lt(use(pa(7, y), proj(hyp(Y.dy(y)), 0)), yB),
                    r, hyp(LT(r, B)), first, hyp(read(w, Z, r)))
        start = giveall(Z, rw(root, lambda t: F(Z, t), base))
        kg = lt_le(at(D.gt, k), hyp(LE(suc(k), g)))
        prev = use(hyp(I(k)), weak_lt(kg))
        kh = lt_le(kg, gh)

        def use_change(lx, lz, data):
            readx, readz, eq = split(data, 3)
            same = unique(w, lw, suc(k), add_lt(kh, O), z, lz, r, hyp(LT(r, B)), readz, hyp(read(w, suc(k), r)))
            out = trans(flip(eq), same)
            under = left(flip(out), hyp(LE(r, y)))
            ix = le_le(D.in_sum(x, x), under)
            previous = apply(inst(prev, x, lx), readx, ix)
            return rw(out, lambda t: F(suc(k), t), step(k, x, kh, ix, under, previous))
        after = giveall(suc(k), wrap_ex(inst(changes, k, kg), [x, z], use_change))
        prog = induction(k, I(k), start, after)
        return apply(inst(use(at(prog, g), pa(15, g)), y, yB), last, pa(15, y))
    return get(sg, w, take)


def scale(g, y, sg, gh, py, yB):
    n = V(2380)
    top = hyp(LT(mul(n, y), B))
    ln = le_lt(right(pa(12, y, n), D.factor(py, n)), top)
    F = lambda k, r: seq(k, n, mul(n, r))
    init = rw(flip(pa(10, n)), lambda r: seq(Z, n, r), first(n, ln))

    def more(k, x, kh, ix, under, previous):
        lv = le_lt(P.scale(n, ix), top)
        l2 = L(pa(14, n, x, x), le_lt(P.scale(n, under), top))
        a = cut(ln, append(k, n, mul(n, x), kh, lv, l2, previous))
        return rw(flip(pa(14, n, x, x)), lambda r: seq(suc(k), n, r), a)
    out = walk(g, y, sg, gh, yB, init, more, F)
    return gen(n, intro(top.f, out))


def double_range(g, y, sg, gh, py, yB):
    first, inc, _, square, finish = secondlim

    def more(k, x, kh, ix, under, previous):
        return use(at(inc, k, x), previous)
    F = lambda k, r: W.sub(W.sub(A.step(k, r), A.N, N), A.n, O)
    pr = walk(g, y, sg, gh, yB, first, more, F)
    t, u = g, y
    unit = O
    eq = Y.one_l(g)
    for _ in range(20):
        pr = use(at(square, t, u), pr)
        eq = combine(distribute_right(unit, unit, g), lift(eq, twice))
        t, u = twice(t), mul(u, u)
        unit = twice(unit)
    assert unit == ms
    limit = hyp(LE(mul(ms, y), h))
    tall = left(eq, le_le(P.scale(ms, D.from_succ(g, y, hyp(LT(g, suc(y))))), limit))
    last = apply(at(finish, t, u), pr, tall, hyp(LE(N, u)))

    def take(lj, p):
        lj1 = right(flip(eq), D.from_succ(J, t, lj))
        exact = rw(Y.one_l(N), lambda r: seq(J, O, r), p)
        return give(Bex(J, suc(mul(ms, g)), seq(J, O, N)), J, D.bounded_succ(lj1), exact)
    return get(last, J, take)


def main():
    py = proj(hyp(Y.dy(y)), 0)
    yB = hyp(LT(y, B))
    limit = hyp(LE(mul(ms, y), h))
    ge = hyp(LE(N, span.up(y, 20)))
    pm = pa(6)
    for _ in range(20):
        pm = twice_pos(pm)
    yh = le_le(D.factor(pm, y), limit)
    _, _, linear, _, finish = firstlim
    small = apply(at(finish, y, suc(y)), at(linear, y), yh, weak_lt(at(D.gt, y)))

    def got(lg, sy):
        sy = rw(Y.one_l(y), lambda r: seq(g, O, r), sy)
        gh = le_le(D.from_succ(g, y, lg), yh)
        big = cut(lg, double_range(g, y, sy, gh, py, yB))
        scaled = scale(g, y, sy, gh, py, yB)
        # Universal closure of scaled is after the existential witnesses.
        # Export the actual rule to materialize at any n with ny < B.
        out = pack(sy, big, scaled)
        return give(Bex(g, suc(y), out.f), g, lg, out)
    result = get(small, g, got)
    return gens([*pars, y, N], intros([*base, limit.f, ge.f], result))


if __name__ == '__main__':
    setup1(sys.argv[1])
    W.finish(main())
