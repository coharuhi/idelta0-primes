"""One bounded induction for all padded intervals and label prefixes, including the base collision argument."""
from subtotals import *


def init_int(path):
    setup_state(path)
    global Z, O, frm, high, b, x0, x1, y0, y1, q, Q, J, I, L, K, A0, C0, e, d, r, j, i, p, v, c, g, z, h, T, u, w, scale, derive, eq, adj, params, ip, iv, cv, ss, guards, grid, totality, collision, room, cap
    Z, O, frm, high = AC.Z, AC.O, AC.frm, AC.high
    b, x0, x1, y0, y1 = vv(141, 5)
    q, Q, J, I, L, K, A0, C0, e, d, r = params = vv(920, 11)
    j, i, p, v, c, g, z, h, T, u, w = vv(931, 11)
    eq, adj, derive = setup_normal()
    ip = [(i, I), (p, L)]
    cap = suc(A0)
    iv = [*ip, (v, cap)]
    cv = [(V(3402), q), (V(3403), cap)]
    ss = mul(q, q)
    room = twice(mul(ss, A0))
    guards = [*AC.guards[:6], LT(mul(high, A0), frm[1]), LE(ss, high)]
    grid = [LE(twice(O), q), LE(r, ss), LE(mul(suc(ss), d), e), LE(twice(mul(twice(suc(J)), e)), A0)]
    totality = Ball(x0, twice(b), Bex(y0, b, R(x0, y0)))
    collision = Bex(x0, twice(b), Bex(x1, twice(b), Bex(y0, b, conj(R(x0, y0), R(x1, y0), -EQ(x0, x1)))))


def context0():
    return [*frm, b, V(977), q, Q, J, I, L, K, A0, C0, e, d, r]


def valid(j, i, p):
    return R(sums.address(171, [*context0(), j, i, p]), Z)


def root(j, i, p, v):
    return R(sums.address(172, [*context0(), j, i, p]), v)


def piece(i, p):
    return S.array(173, [*context0(), i, p])


def child(j, i, p):
    return S.array(174, [*context0(), j, i, p])


def level(j):
    return add(mul(A0, r), mul(suc(twice(j)), e))


def array_tests(n, f):
    S.q, S.c, S.room = n, A0, mul(n, A0)
    return AND(*S.single(f))


def covers(n, f, fee):
    return every([(w, suc(mul(n, A0)))], [weights(n, A0, f, w)], LE(mul(C0, v), add(mul(C0, w), fee)))


def onehole(y):
    return IF(LT(y, b), every([(x0, twice(b)), (x1, twice(b))], [R(x0, y), R(x1, y)], EQ(x0, x1)))


def head(i, c):
    return add(mul(q, i), c)


def append(p, g):
    return add(mul(K, p), g)


def btests():
    a, t = vv(3402, 2)
    f = piece(i, p)
    unit = every([(a, r), (t, cap)], [f(a, t), onehole(add(mul(r, i), a))], LE(mul(C0, t), add(A0, d)))
    return every(iv, [valid(Z, i, p), root(Z, i, p, v)], conj(array_tests(r, f), unit, covers(r, f, d)))


def passing(j, c, T):
    return every([(g, K), (z, cap)], [root(j, head(i, c), append(p, g), z)], LE(mul(C0, z), T))


def stests():
    a, t = vv(3402, 2)
    f = child(j, i, p)
    legal = every([(a, q), (g, K)], [], conj(LT(head(i, a), I), LT(append(p, g), L), valid(j, head(i, a), append(p, g))))
    project = every([(a, q), (t, cap), (T, suc(room))], [f(a, t), passing(j, a, T)], LE(mul(mul(q, C0), t), add(T, e)))
    return every([(j, J), *iv], [valid(suc(j), i, p), root(suc(j), i, p, v)],
                 conj(array_tests(q, f), legal, project, covers(q, f, e)))


def conclusion(j):
    return every(iv, [valid(j, i, p), root(j, i, p, v)], LE(mul(C0, v), level(j)))


def prove():
    base0, step0 = map(hyp, [btests(), stests()])
    bound0, rr, price, small = map(hyp, grid)
    large, short = map(hyp, guards[-2:])
    pos = le_lt(pa(5, O), at(D.gt, O))
    pq = lt_le(pos, bound0)
    sq = le_le(D.factor(pq, q), short)
    ip0 = [(a, hyp(LT(a, h))) for a, h in iv]
    a, t = vv(3402, 2)
    lt = hyp(LT(t, cap))

    def single(y):
        lx, lz = hyp(LT(x0, twice(b))), hyp(LT(x1, twice(b)))
        yes = intro_exists(collision, [(x0, lx), (x1, lz), (y, hyp(LT(y, b)))], pack(hyp(R(x0, y)), hyp(R(x1, y)), hyp(-EQ(x0, x1))))
        same = prove_by_contra(-EQ(x0, x1), yes, hyp(-collision))
        return intro(LT(y, b), intro_all([(x0, twice(b)), (x1, twice(b))], intros([R(x0, y), R(x1, y)], same)))

    def induction0():
        hx = [valid(Z, i, p), root(Z, i, p, v)]
        supply, unit, un = split(apply(many(base0, *ip0), *map(hyp, hx)), 3)
        la = hyp(LT(a, r))
        f = piece(i, p)
        bound = apply(many(unit, (a, la), (t, lt)), hyp(f(a, t)), single(add(mul(r, i), a)))
        point = intro_all([(a, r), (t, cap)], intro(f(a, t), bound))
        avail, law = install(r, A0, f, C0, add(A0, d), large, le_le(rr, short), supply, point)

        def end(lw, hw):
            union = use(inst(un, w, lw), hw)
            subtotal = use(inst(law, w, lw), hw)
            return derive(mul(C0, v), level(Z), union, subtotal, P.scale(d, rr), price)
        return intro_all(iv, intros(hx, get(avail, w, end)))
    start = intro(LE(Z, J), induction0())
    print('base', W.proofs, flush=True)

    def inv(j):
        return IF(LE(j, J), conclusion(j))
    more = hyp(LE(suc(j), J))
    lj = lt_le(at(D.gt, j), more)
    old = use(hyp(inv(j)), weak_lt(lj))
    hx = [valid(suc(j), i, p), root(suc(j), i, p, v)]
    supply, legal, project, un = split(apply(many(step0, (j, lj), *ip0), *map(hyp, hx)), 4)
    la, lg, hz = hyp(LT(a, q)), hyp(LT(g, K)), hyp(LT(z, cap))
    i1, p1 = head(i, a), append(p, g)
    ix, px, ok = split(many(legal, (a, la), (g, lg)), 3)
    target = apply(many(old, (i1, ix), (p1, px), (z, hz)), ok, hyp(root(j, i1, p1, z)))
    passed = intro_all([(g, K), (z, cap)], intro(root(j, i1, p1, z), target))
    err = mul(twice(suc(J)), e)
    less = derive(suc(twice(j)), twice(suc(J)), more, weak_lt(lj), pa(5, twice(O)))
    err1 = derive(mul(suc(twice(j)), e), A0, P.scale(e, less), pa(5, err), small)
    cap1 = derive(level(j), room, P.scale(A0, rr), err1, D.factor(pq, A0), P.scale(A0, D.factor(pq, q)))
    f = child(j, i, p)
    val = apply(many(project, (a, la), (t, lt), (level(j), D.bounded_succ(cap1))), hyp(f(a, t)), passed)
    limit = intro_all([(a, q), (t, cap)], intro(f(a, t), val))
    cost = add(level(j), e)
    avail, law = install(q, A0, f, mul(q, C0), cost, large, sq, supply, limit)

    def end(lw, hw):
        subtotal = use(inst(law, w, lw), hw)
        raw = left(pa(11, q, C0, w), subtotal)
        once = cancel_times(pq, raw)
        together = use(inst(un, w, lw), hw)
        return derive(mul(C0, v), level(suc(j)), once, together)
    step = intro(more.f, intro_all(iv, intros(hx, get(avail, w, end))))
    final = induction(j, inv(j), start, step)
    return gens([*frm, b, V(977), *params], intros([*guards, *grid, base0.f, step0.f, -collision], final))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
