"""Realize the local projection estimate on a successor child of the interval proof."""
from layers import *
from raised import grow_le
from walk_image import hit_word


def motion(ctx, j, p, Y):
    def edit(t, v):
        tag, args = PN.locate(t)
        if tag == 207 and len(args) == 1:
            return literal(186, [*ctx, suc(j), p, *args], v)
        if tag == 208 and len(args) == 2:
            return literal(186, [*ctx, j, add(mul(ctx[11], p), args[0]), args[1]], v)
        if tag == 209 and len(args) == 3:
            return literal(209, [*ctx, j, Y, *args], v)
        return R(t, v)
    return edit


def bind(ctx, j, p, i, Y):
    b, q, K, C, r = ctx[4], ctx[6], ctx[11], ctx[13], ctx[16]
    M = mul(C, Y)
    N = mul(C, mul(q, Y))
    src = [*ctx, j, p, i, Y]

    def appended(a):
        return add(mul(K, p), a)

    def previous(a, v):
        return U.graph(ctx, j, appended(a), suc(j), i, v)

    def edit(t, v):
        tag, args = PN.locate(t)
        if tag == 180 and len(args) == 2:
            address = [*ctx, suc(j), p, suc(j), i]
            return grafted(N, args[0], literal(176, address, v), literal(185, [*address, *args], v))
        if tag == 199 and len(args) == 6:
            s, c, h, a, t0, k = args
            active = conj(EQ(s, W.Z), EQ(c, q), EQ(t0, M))
            return AND(IF(active, previous(a, v)), IF(-active, literal(204, [*src, *args], v)))
        if tag == 201 and len(args) == 2 and v == W.Z:
            a, z = args

            def endpoint(x, y):
                return literal(186, [*ctx, j, appended(a), x], y)
            return image0(endpoint, b, mul(r, Y), i, z)
        if tag == 203 and len(args) == 3 and v == W.Z:
            c, w, z = args
            hit = hit_word(b, mul(r, Y), i, M, rep(q, 15), c, w, z)
            return PN.changegraph(hit, motion(ctx, j, p, Y))
        return R(t, v)
    return edit


def prove():
    Z, O = W.Z, W.O
    b, q, Q, J, L, r = IB.b, IB.q, IB.Q, IB.J, IB.L, IB.r
    j, p, T, v = IB.j, IB.p, IB.T, IB.v
    m, gamma = vv(1400, 2)
    i, Y = vv(1700, 2)
    d, aux = V(976), V(977)
    W0, K = rep(q, 15), rep(q, 16)
    _, C, A, e = sizes(q, d)
    ctx = [*AC.frm, b, aux, q, Q, J, Q, L, K, A, C, e, d, r]
    M, N = mul(C, Y), mul(C, mul(q, Y))
    cap = suc(A)
    ss = square(q)
    id0 = vv(1710, 21)
    source = expand.copy('affine_projection', bind(id0[:17], *id0[17:]))
    values = [*AC.frm, q, M, A, gamma, W0, C, d, T, m, J, Q]
    main = at(gens(id0, at(source, *values)), *ctx, j, p, i, Y)
    print("predicate instance", W.proofs, flush=True)
    frame = [*AC.guards[:6], LT(mul(AC.high, A), AC.frm[1]), LE(ss, AC.high)]
    strong = [LE(num(12), q), LE(suc(J), q), LT(b, mul(Q, twice(q))), LE(price(q, gamma), d)]
    rankhs = base_laws(q, m, J, Q)
    extra = [LT(Z, d), LE(K, AC.high)]
    ground = [rank(q, m, j, Y), LE(mul(q, Y), Q)]
    base = list(map(hyp, rankhs))
    dy = base[2]
    pq = proj(dy, 0)
    big, thin, hi, paid = map(hyp, strong)
    dpos, short = map(hyp, extra)
    dY = proj(hyp(ground[0]), 0)
    le = hyp(ground[1])
    dyQ = proj(base[3], 0)
    fee = apply(at(reuse.copy('fees'), b, q, J, Q, d, gamma), big, thin, dy, dyQ, hi, paid)
    dC, _, _, _, _, _, rate = split(fee, 7)
    eq, adj, derive = setup_normal()
    dM = mult(smooth.products(), dC, dY)
    small = P.scale(C, le_le(D.factor(pq, Y), le))
    two = derive(twice(O), q, big, pa(5, num(10)))
    inc = derive(suc(q), ss, P.scale(q, two), use(pa(7, q), pq))
    charge = adj(use(at(rate, suc(q)), inc), mul(C, mul(depth(q, J), mul(add(twice(O), q), gamma))), d)
    v0 = pa(15, power(q, 16))
    for a in range(16, 19):
        v0 = le_le(v0, adj(D.factor(pq, power(q, a)), power(q, a), power(q, a + 1)))
    room = derive(mul(C, mul(ss, gamma)), d, P.scale(gamma, v0), paid)

    def mulpos(x, y):
        return D.L(pa(9, D.data(x)[1]), D.mul_l(x, y))
    pos = {1: pq}

    def pd(k):
        if k not in pos:
            t = pd(k // 2)
            r0 = mulpos(t, t)
            pos[k] = r0 if k % 2 == 0 else mulpos(pq, r0)
        return pos[k]
    pA = mulpos(pd(10), dpos)
    pB = mulpos(proj(dC, 0), pA)
    pW = lt_le(pq, grow_le(pq, 15))
    pK = mulpos(pW, pW)
    lw = le_le(D.factor(pW, W0), short)
    cost = le_lt(P.scale(AC.high, use(pa(7, A), pA)), hyp(frame[-2]))
    first = apply(main, *map(hyp, frame[:-1]), le_le(D.factor(pq, q), hyp(frame[-1])), dy, dM, two, pB, pK, room)
    edit = bind(ctx, j, p, i, Y)

    def node(t, k, v):
        return edit(sums.address(180, [t, k]), v)
    whole = conj(*typed(node, N, A, gamma))
    swap = rw(eq(N, mul(q, M)), lambda n: conj(*typed(node, n, A, gamma)), hyp(whole))
    after = apply(first, swap, *base, small, charge, short, cost)
    lines = conditions(after, 9)
    cx = id0[:17]
    j0, p0, _, y0 = id0[17:]
    turn = expand.copy('transition', motion(cx, j0, p0, y0))
    typed0 = at(turn, b, q, W0, M, W0)
    actual = at(gens([*cx, j0, p0, y0], typed0), *ctx, j, p, Y)
    requirement = conditions(actual, 1)[0]
    heads = lines[:3] + [requirement]
    drift, joint = lines[-2:]
    a0, x0 = vv(3402, 2)

    def prev(a, v):
        return U.graph(ctx, j, add(mul(K, p), a), suc(j), i, v)
    passing = every([(IB.g, K), (IB.z, cap)], [prev(IB.g, IB.z)], LE(mul(C, IB.z), T))
    a = hyp(LT(a0, K))
    lv = hyp(LT(x0, cap))
    src = edit(sums.address(199, [Z, q, Z, a0, M, Z]), x0)
    hit = use(proj(hyp(src), 0), pack(refl(Z), refl(q), refl(M)))
    item = use(many(hyp(passing), (a0, a), (x0, lv)), hit)
    top = intro_all([(a0, K), (x0, cap)], intro(src, item))
    assert top.f == lines[6]
    allowed = suc(twice(mul(ss, A)))
    joint0 = every([(T, allowed)], [passing], joint)
    needs = conj(*heads, drift, joint0)
    *proofs, mean, indep = split(hyp(needs), 6)
    input0 = use(inst(indep, T, hyp(LT(T, allowed))), hyp(passing))
    covered = at(use(actual, proofs[-1]), mul(r, Y), i)
    assert covered.f == lines[3], (covered.f, lines[3])
    checks = apply(after, *proofs[:3], covered, lw, pW, top, mean, input0)
    last = proj(checks, 1)
    graph = U.graph(ctx, suc(j), p, suc(j), i, v)
    src0 = hyp(graph)
    pair0 = plant(N, src0, literal(185, [*ctx, suc(j), p, suc(j), i, N, Z], v))
    entry = rw(eq(N, mul(q, M)), lambda t: node(t, Z, v), pair0)
    paid0 = use(inst(last, v, hyp(LT(v, cap))), entry)
    z = V(965)

    def finish(lz, info):
        return give(budget0(q, d, T, v, z), z, lz, info)
    ans = get(paid0, z, finish)
    result = intro_all([(v, cap), (T, allowed)], intros([graph, passing], ans))
    return gens([b, *AC.frm, aux, q, Q, J, L, d, m, gamma, r, j, p, i, Y],
                intros([*frame, *strong, *rankhs, *extra, *ground, whole, needs], result))


if __name__ == '__main__':
    init_blocks(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
