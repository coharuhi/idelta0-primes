"""Count a short Boolean matrix by row prefixes inside each column. The inner and outer sums have distinct binders."""
from walk_at_rank import *
import counts as CT, prefix_table as PT
from blocks_of_terms import choose_all
from contextlib import contextmanager


def incidence(i, j):
    return literal(222, [i, j], W.Z)


def incidence2(i, j):
    return literal(223, [i, j], W.Z)


def extra(j):
    return literal(224, [j], W.Z)


def frame_mass(m, n):
    return [*AC.guards, LE(m, AC.high), LE(n, AC.high), LT(mul(AC.high, mul(m, W.O)), AC.frm[1])]


def matrix_bound(m, n):
    return suc(mul(n, mul(m, W.O)))


@contextmanager
def outer(m, n):
    old = PT.i, PT.t, PT.q, PT.c, PT.room
    PT.i, PT.t = vv(3415, 2)
    PT.q, PT.c = n, mul(m, W.O)
    PT.room = mul(n, PT.c)
    try:
        yield
    finally: PT.i, PT.t, PT.q, PT.c, PT.room = old


def col(m, F, i, j, x):
    return CT.scan0(m, lambda r: F(r, j), i, x)


def row(n, F, i, x):
    return CT.scan0(n, lambda j: F(i, j), n, x)


def mass(m, n, F, i, k, v):
    with outer(m, n):
        return PT.scan(lambda j, x: col(m, F, i, j, x), k, v)


def comparison(n, M, A, B, F, available1, available2, point, exact):
    """Sum a pointwise equality or inequality A(j) <= B(j)+[F(j)]."""
    j, x, y, z, u, v, w, a, b = vv(2640, 9)
    Z, O = W.Z, W.O
    _, _, derive = setup_normal()
    flags = CT.Count(n, F)
    X, Y = A[0], B[0]
    idx = [(x, M), (y, M), (z, CT.bound(n))]
    lx, ly, lz = [h for _, h in slots0(idx)]

    def test(j):
        return [X(j, x), Y(j, y), flags.val(j, z)]

    def rhs(x, y, z):
        return (EQ if exact else LE)(x, add(y, z))

    def inv(j):
        return IF(LE(j, n), every(idx, test(j), rhs(x, y, z)))

    def wrap(j, proof):
        return intro(LE(j, n), intro_all(idx, intros(test(j), proof)))

    def conclude(x, y, z, es, other=()):
        pos = derive(x, add(y, z), *[same_le(e) for e in es], *other)
        if not exact:
            return pos
        return D.anti(pos, derive(add(y, z), x, *[same_le(flip(e)) for e in es]))
    initx = use(inst(A[2], x, lx), hyp(X(Z, x)))
    inity = use(inst(B[2], y, ly), hyp(Y(Z, y)))
    base = wrap(Z, conclude(x, y, z, [initx, flip(inity), flip(flags.initial(z))]))
    more = hyp(LE(suc(j), n))
    lj = lt_le(at(D.gt, j), more)
    old = use(hyp(inv(j)), weak_lt(lj))

    def step(ls, ps):
        lu, lv, lw, la, lb = ls
        hx, hy, hz, ha, hb = ps
        ih = apply(many(old, (u, lu), (v, lv), (w, lw)), hx, hy, hz)

        def advance(H, s, l, r, lr, t, lt, h, g):
            return apply(many(H[3], (j, lj), (s, l), (r, lr), (t, lt)), hyp(H[0](suc(j), s)), h, g)
        ex = advance(A, x, lx, u, lu, a, la, hx, ha)
        ey = advance(B, y, ly, v, lv, b, lb, hy, hb)

        def use0(flag):
            ez = cut(hz, flags.step(j, lj, z, w, lw, flag))
            inc = point(j, lj, a, la, b, lb, ha, hb, flag)
            es = [ex, flip(ey), flip(ez)]
            if exact:
                return conclude(x, y, z, [*es, ih, inc])
            return conclude(x, y, z, es, [ih, inc])
        return by_cases(F(j), use0, use0)
    inputs = [(u, at(A[1], j)), (v, at(B[1], j)), (w, at(flags.exists, j)), (a, available1(j, lj)), (b, available2(j, lj))]
    nxt = wrap(suc(j), choose_all(inputs, step))
    return use(at(induction(j, inv(j), base, nxt), n), pa(15, n))


def matrix(m, n, mark):
    i, j = V(2650), V(2660)
    rows = CT.Count(m, lambda r: mark(r, j))
    guards = frame_mass(m, n)

    def one(i):
        with outer(m, n):
            f = lambda j, x: col(m, mark, i, j, x)
            av = intro_all([(PT.j, n)], at(gen(j, at(rows.exists, i)), PT.j))
            solo = intro_all([(PT.j, n)], at(gen(j, at(rows.single, i)), PT.j))
            return PT.prefix(f, list(map(hyp, [*guards[:6], guards[-1], guards[-2]])), av, solo)

    def mass0(i):
        return lambda k, v: mass(m, n, mark, i, k, v)
    av, _, init, step = one(i)
    V0 = gens([j], rows.exists)

    def new(i0):
        def replace(p):
            return at(gen(i, p), i0)
        return (mass0(i0), replace(av), replace(init), replace(step))
    return new, lambda i, k: at(V0, k, i), rows


def prove():
    m, n, i, j, x, y, u, a = vv(2651, 8)
    Z, O = W.Z, W.O
    hs = frame_mass(m, n)
    M = matrix_bound(m, n)
    info, cell, cols = matrix(m, n, incidence)
    current = info(i)
    get0 = gen(i, pack(gen(j, at(current[1], j)), current[2], current[3]))
    low = info(Z)

    def zero(k, x):
        return low[0](k, x)
    lx = hyp(LT(x, M))

    def inv(k):
        return IF(LE(k, n), every([(x, M)], [zero(k, x)], EQ(x, Z)))

    def wrap(k, value):
        return intro(LE(k, n), intro_all([(x, M)], intro(zero(k, x), value)))
    init = wrap(Z, use(inst(low[2], x, lx), hyp(zero(Z, x))))
    more = hyp(LE(suc(j), n))
    lj = lt_le(at(D.gt, j), more)
    before = use(hyp(inv(j)), weak_lt(lj))

    def step(lu, old, la, entry):
        prior = use(inst(before, u, lu), old)
        e = apply(many(low[3], (j, lj), (x, lx), (u, lu), (a, la)), hyp(zero(suc(j), x)), old, entry)
        c0 = use(inst(at(gen(V(2660), cols.zero), j), a, la), entry)
        return combine(e, lift(c0, lambda t: add(u, t)), pa(1, u), prior)
    nxt = get(at(low[1], j), u, lambda *ar: get(cell(Z, j), a, lambda *bs: step(*ar, *bs)))
    base = use(at(induction(j, inv(j), init, wrap(suc(j), nxt)), n), pa(15, n))
    li = hyp(LT(i, m))

    def atj(k, lk, a, la, b, lb, ha, hb, flag):
        bit = O if flag.f == incidence(i, k) else Z
        succ0 = at(gen(V(2660), cols.succ), k)
        step = many(succ0, (i, li), (a, la), (b, lb), (bit, at(D.gt if bit == O else D.zgt, O)))
        return apply(step, ha, hb, CT.make0(lambda r: incidence(r, k), i, flag))
    addrow = comparison(n, M, info(suc(i)), current, lambda j: incidence(i, j), lambda j, lj: cell(suc(i), j), lambda j, lj: cell(i, j), atj, True)
    return gens([*AC.frm, m, n], intros(hs, pack(get0, base, intro_all([(i, m)], addrow))))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
