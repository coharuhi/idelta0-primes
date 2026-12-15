"""Insert the affine projection proof for the same successor children as in the interval proof."""
from graft import *
from fees import price
from precision import sizes, budget0
from advance_rank import mult
import uniform as U
from domains import valid0


def conditions(p, k):
    hs = []
    f = p.f
    for _ in range(k):
        op, l, f = W.expr[f]
        assert op == '|'
        hs.append(-l)
    return hs


def expand_local():
    # Keep every context variable free and fresh until all original quantifiers are opened.
    cx = vv(1450, 17)
    j, p, k, i, h, n = extra = vv(1467, 6)

    def map0(x, v):
        tag, args = PN.locate(x)
        if tag == 184 and len(args) == 1:
            return literal(186, [*cx, j, p, *args], v)
        if tag == 189 and len(args) == 0:
            return U.graph(cx, j, p, k, i, v)
        if tag == 180 and len(args) == 2:
            return literal(185, [*cx, j, p, k, i, *args], v)
        if tag in (182, 190) and len(args) == (3 if tag == 182 else 1):
            arg = add(mul(n, i), args[0])
            if tag == 190:
                return U.graph(cx, j, p, h, arg, v)
            return literal(185, [*cx, j, p, h, arg, *args[1:]], v)
        return R(x, v)
    run = expand.copy('graft', map0)
    N = V(1475)
    gamma = V(1401)
    q, Q, J, A = cx[6], cx[7], cx[8], cx[12]
    one, upper, merge = split(at(run, q, V(1400), J, Q, N, A, gamma, cx[4]), 3)
    return gens([*cx, *extra, N], pack(one, upper, at(merge, *cx[:4])))


def prove():
    Z, O = W.Z, W.O
    b, q, Q, J, L, K, r = IB.b, IB.q, IB.Q, IB.J, IB.L, IB.K, IB.r
    j, i, p, v, g, h, T, w = IB.j, IB.i, IB.p, IB.v, IB.g, IB.h, IB.T, IB.w
    d, aux = V(976), V(977)
    m, gamma = vv(1400, 2)
    _, C, A, e = sizes(q, d)
    K = rep(q, 16)
    ctx = [*AC.frm, b, aux, q, Q, J, Q, L, K, A, C, e, d, r]
    ss = square(q)
    cap = suc(A)
    a, t = vv(3402, 2)
    Y = V(1480)
    ip = [(i, Q), (p, L)]
    iv = [*ip, (v, cap)]
    frame = [*AC.guards[:6], LT(mul(AC.high, A), AC.frm[1]), LE(ss, AC.high)]
    strong = [LE(num(12), q), LE(suc(J), q), LT(b, mul(Q, twice(q))), LE(price(q, gamma), d)]
    rankhs = base_laws(q, m, J, Q)
    base = list(map(hyp, rankhs))
    big, thin, hi, paid = map(hyp, strong)
    dy = base[2]
    dQ = proj(base[3], 0)
    fee = apply(at(reuse.copy('fees'), b, q, J, Q, d, gamma), big, thin, dy, dQ, hi, paid)
    dC, dtop, less, capacity, dsmall, point, rule = split(fee, 7)
    eq, adj, derive = setup_normal()
    prod = smooth.products()
    ready = at(expand_local(), *ctx)
    print("inserted", W.proofs, flush=True)
    size = [LT(Z, r), LE(b, mul(Q, r)), LE(mul(Q, r), add(b, Q))]
    positive = hyp(size[0])

    def graph(j, p, k, i):
        return lambda v: U.graph(ctx, j, p, k, i, v)

    def local(j, p, k, i, h, n, N):
        return split(at(ready, j, p, k, i, h, n, N), 3)

    def bounds(n):
        low = D.from_succ(r, ss, hyp(LT(r, suc(ss)))) if n == r else D.factor(proj(dy, 0), q)
        return low, le_le(low, hyp(frame[-1]))

    def union(k, h, n, s, N, dN, enough, pos):
        final = at(local(k, p, suc(k), i, h, n, N)[2], s, i, n)
        low, short = bounds(n)
        pre = apply(final, *map(hyp, frame[:-1]), short, *base, dN, enough)
        return pre, conditions(pre, 2)

    def finish(pre, data, n, raw, err):
        supply, cmp = split(apply(pre, *data))
        lw = hyp(LT(w, suc(mul(n, A))))
        lv = hyp(LT(v, cap))
        obj = use(many(cmp, (v, lv), (w, lw)), raw)
        need = conditions(obj, 1)[0]
        val = use(obj, hyp(need))
        cost = use(at(rule, n), bounds(n)[0])
        if err == e:
            cost = le_le(cost, dsmall)
        small = derive(mul(C, v), add(mul(C, w), err), P.scale(C, val), cost)
        return supply, intro_all([(w, suc(mul(n, A)))], intro(need, small))
    base0 = valid0(ctx, Z, i, p)
    name = add(mul(r, i), a)
    # The root address at level zero is exactly 0+1, as in the older indexed proof.
    raw = hyp(graph(Z, p, suc(Z), i)(v))
    some = graph(Z, p, Z, name)
    first, tests = union(Z, Z, r, O, C, dC, less, pa(6))
    # The singleton child has width one, whereas the parent in the union is r*1.
    unit = at(gen(i, local(Z, p, Z, i, Z, Z, C)[0]), name, name)
    single = apply(unit, *base, dC, less)
    leaf, respect = conditions(single, 2)
    parent, children = tests
    bh = [respect, parent, children]
    facts = every(ip, [base0], conj(*bh))
    index = [(x, hyp(LT(x, n))) for x, n in ip]
    resp, main, child = split(use(many(hyp(facts), *index), hyp(base0)), 3)
    supplied, compared = finish(first, [main, child, pa(6)], r, raw, d)
    atom = hyp(singleton(b, name))
    limit = apply(single, inst(child, a, hyp(LT(a, r))), resp, atom)
    actual = use(inst(limit, t, hyp(LT(t, cap))), hyp(some(t)))
    bound = derive(mul(C, t), add(A, d), actual, point)
    units = intro_all([(a, r), (t, cap)], intros([some(t), atom.f], bound))
    start = intro_all(iv, intros([base0, raw.f], pack(supplied, units, compared)))
    print('base', W.proofs, flush=True)
    # At successor j+1 the parent's cube has C*q*Y points for rank j at Y.
    k = suc(j)
    legal = valid0(ctx, k, i, p)
    raw = hyp(graph(k, p, suc(k), i)(v))
    X = mul(q, Y)
    N = mul(C, X)
    s = mul(r, Y)
    flag = rank(q, m, j, Y)
    fits = LE(X, Q)
    dY = proj(hyp(flag), 0)
    dN = mult(prod, dC, mult(prod, dy, dY))
    takes = P.scale(C, hyp(fits))
    ps = D.L(pa(9, r), D.mul_l(positive, proj(dY, 0)))
    pre, tests = union(k, k, q, s, N, dN, takes, ps)

    head = add(mul(q, i), a)
    f = graph(k, p, k, head)
    prev = graph(j, add(mul(K, p), g), suc(j), head)
    passing = every([(g, K), (IB.z, cap)], [prev(IB.z)], LE(mul(C, IB.z), T))
    projection = every([(a, q), (t, cap), (T, suc(twice(mul(ss, A))))], [f(t), passing], budget0(q, d, T, t, V(965)))
    index0 = [(j, J), *ip]
    extra = [LT(Z, d), LE(K, AC.high)]
    localrule = at(reuse.copy('moved_step'), b, *AC.frm, aux, q, Q, J, L, d, m, gamma, r, j, p, head, Y)
    prepared = apply(localrule, *map(hyp, [*frame, *strong, *rankhs, *extra, flag, fits]))
    _, required = conditions(prepared, 2)
    trees = every([(Y, suc(Q))], [flag, fits], conj(*tests, Ball(a, q, required)))
    stepdata = every(index0, [legal], trees)
    lj = hyp(LT(j, J))
    branch = use(many(hyp(stepdata), (j, lj), *index), hyp(legal))
    pred = apply(at(reuse.copy('rank_step'), J, q, m), *base[:3])
    D1, D2, M0, X0 = vv(1481, 4)

    def read(l1, l2, data):
        width = proj(proj(data, 0), 0)

        def level(lm, decl):
            _, eq0, _, found = split(decl, 4)
            same = combine(pa(3, O, M0), flip(eq0), base[1], pa(3, m, O))
            match = cancel_left(same, M0, m)

            def witness(lx, wit):
                rank0 = rw(match, lambda a: rank(q, a, k, X0), proj(wit, 1))
                smaller = apply(at(pred, j, X0), le_lt(D.discard(j, J, lj), base[0]), rank0)

                def choose0(ly, prior):
                    rel, mark = split(prior)
                    le = left(flip(rel), D.from_succ(X0, Q, lx))
                    top, parts, localdata = split(apply(inst(branch, Y, lt_trans(ly, lx)), mark, le), 3)
                    la = hyp(LT(a, q))
                    av, one, avg, _ = split(inst(parts, a, la), 4)
                    claim = apply(prepared, pack(av, one, avg), inst(localdata, a, la))
                    push = intro_all([(a, q), (t, cap), (T, suc(twice(mul(ss, A))))],
                              many(claim, (t, hyp(LT(t, cap))), (T, hyp(LT(T, suc(twice(mul(ss, A))))))))
                    assert push.f == projection
                    ok, comparison = finish(pre, [top, parts, ps], q, raw, e)
                    return cut(mark, cut(le, pack(ok, push, comparison)))
                return get(smaller, Y, choose0)
            return get(found, X0, witness)
        return get(width, M0, level)
    result = wrap_ex(hyp(legal), [D1, D2], read)
    step = intro_all([*index0, (v, cap)], intros([legal, raw.f], result))
    print("step", W.proofs, flush=True)
    N = mul(C, Q)
    last = at(local(J, Z, suc(J), Z, Z, Z, N)[1], mul(Q, r))
    on = apply(last, *base, dtop, pa(15, N))
    law, _, ident = conditions(on, 3)
    endfacts = AND(law, ident)
    u, vv0 = split(hyp(endfacts))
    exists, cover = split(apply(on, u, capacity, vv0))
    guard = conditions(cover, 1)[0]
    old = use(cover, hyp(guard))
    last0 = graph(J, Z, suc(J), Z)
    exists = get(exists, v, lambda lv, p: give(Bex(v, cap, last0(v)), v, lv, p))
    out = use(inst(old, v, hyp(LT(v, cap))), hyp(last0(v)))
    cost = le_le(point, dsmall)
    val = derive(mul(A, twice(b)), mul(Q, add(mul(C, v), e)), out, P.scale(Q, cost))
    low = intro(guard, intro_all([(v, cap)], intro(last0(v), val)))
    needs = every([(r, suc(ss))], size, conj(facts, stepdata, endfacts))
    incoming = split(apply(inst(hyp(needs), r, hyp(LT(r, suc(ss)))), *map(hyp, size)), 3)
    finished = pack(start, step, exists, low)
    for supplied in incoming:
        finished = cut(supplied, finished)
    supply = intro_all([(r, suc(ss))], intros(size, finished))
    return gens([b, *AC.frm, aux, q, Q, J, L, d, m, gamma], intros([*frame, *strong, *rankhs, *extra, needs], supply))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
