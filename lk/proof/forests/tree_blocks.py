"""Dyadic block trees whose indices are aligned integer intervals."""
from height import *
from linearorder import pairlaw


def init_blocks(path):
    init_int(path)
    global Z, O, q, m, J, Q, N, A, g, t, k, v, w, x, y, u, r, l, a, h, b, z, eq, adj, derive, rad, dmax, top, first, slots, T, c, G
    Z, O = W.Z, W.O
    q, m, J, Q, N, A, g = rad = vv(1300, 7)
    t, k, v, w, x, y, u, r, l, a, h, b, z, T, c, G = vv(1310, 16)
    eq, adj, derive = setup_normal()
    dmax = depth(q, J)
    top = mul(floor_size(q), Q)
    first = [*base_laws(q, m, J, Q), smooth.dy(N), LE(N, top)]
    slots = hyp(first[5])


def literal(tag, fields, v):
    return R(sums.address(tag, fields), v)


def mark(i):
    return literal(179, [i], W.Z)


def root(t, k, v):
    return literal(180, [t, k], v)


def fit(t, k):
    return LE(mul(t, suc(k)), N)


def low(t, k):
    return mul(t, k)


def high0(t, k):
    return mul(t, suc(k))


def typed(f, n, A0, E):
    cap = suc(A0)
    jt = [(t, suc(n)), (k, n)]
    local0 = [smooth.dy(t), LE(mul(t, suc(k)), n)]
    av = every(jt, local0, Bex(v, cap, f(t, k, v)))
    unique = every([*jt, (v, cap), (w, cap)], [*local0, f(t, k, v), f(t, k, w)], EQ(v, w))
    children = [f(twice(t), k, v), f(t, twice(k), x), f(t, suc(twice(k)), y)]
    step = every([*jt, (v, cap), (x, cap), (y, cap)],
               [smooth.dy(t), LE(mul(twice(t), suc(k)), n), *children], pairlaw(v, x, y, E))
    return [av, unique, step]


def leaves(f, n, A0, pred):
    return every([(k, n), (v, suc(A0))], [f(W.O, k, v)],
        AND(IF(pred(k), EQ(v, A0)), IF(-pred(k), EQ(v, W.Z))))


def laws(f, pred):
    return conj(*typed(f, N, A, g), leaves(f, N, A, pred))


def at_node(pr, t, lt, k, lk, dt, fits):
    return apply(many(pr, (t, lt), (k, lk)), dt, fits)


def fits_zero():
    return IB.derive(mul(N, suc(W.Z)), N, pa(15, N))


def at_top(pr):
    return at_node(pr, N, at(D.gt, N), Z, proj(slots, 0), slots, fits_zero())


def root_data(pr, cap):
    av, unique, step, leaves0 = split(pr, 4)
    lv, lw = hyp(LT(v, suc(cap))), hyp(LT(w, suc(cap)))
    one = apply(many(unique, (N, at(D.gt, N)), (Z, proj(slots, 0)), (v, lv), (w, lw)), slots, fits_zero())
    return at_top(av), intro_all([(v, suc(cap)), (w, suc(cap))], one)


def step_data(t, i, li, dt, parent):
    half = proj(dt, 0)
    left0, right0 = twice(i), suc(twice(i))
    rightfit = adj(parent, high0(t, right0), N)
    leftfit = le_le(D.times_l(half, weak_lt(at(D.gt, right0))), rightfit)
    lt0 = D.bounded_succ(le_le(
           derive(t, high0(t, right0), pa(5, mul(t, right0))), rightfit))

    def inside(i, fit):
        return lt_le(at(D.gt, i), le_le(D.factor(half, suc(i)), fit))
    return lt0, (left0, inside(left0, leftfit), leftfit), (right0, inside(right0, rightfit), rightfit)


def install_height(F, start, step):
    def edit(x, y):
        tag, args = PN.locate(x)
        if tag == 178 and len(args) == 1:
            return F(args[0], y)
        return R(x, y)
    kernel = at(expand.copy('height', edit), q, m, J, Q)
    tc = vv(1146, 2)
    result = apply(kernel, *map(hyp, first[:5]), start, gens(tc, at(step, *tc)))
    return use(inst(result, N, D.bounded_succ(hyp(first[6]))), slots)


def below(l, u, lu):
    return D.from_succ(l, u, lu)


def comparison():
    H = V(1330)
    g2 = V(1331)

    def rhs(t, k, x):
        return literal(181, [t, k], x)
    f0, f1 = typed(root, N, A, g), typed(rhs, N, H, g2)
    issue = every([(k, N), (v, suc(A)), (w, suc(H))], [root(O, k, v), rhs(O, k, w)], LE(v, w))
    supply0, law0, supply1, law1 = map(hyp, [f0[0], f0[2], f1[0], f1[2]])
    price = add(g, g2)

    def claim(t, c):
        return every([(k, N), (v, suc(A)), (w, suc(H))], [fit(t, k), root(t, k, v), rhs(t, k, w)],
                     LE(v, add(w, mul(c, price))))
    lk, lv, lw = map(hyp, [LT(k, N), LT(v, suc(A)), LT(w, suc(H))])
    entries = [(k, lk), (v, lv), (w, lw)]
    begin = apply(many(hyp(issue), *entries), hyp(root(O, k, v)), hyp(rhs(O, k, w)))
    begin = adj(begin, v, add(w, mul(Z, price)))
    base = intro_all([(i, D.data(l)[1]) for i, l in entries], intros([fit(O, k), root(O, k, v), rhs(O, k, w)], begin))
    dt, parent = hyp(smooth.dy(t)), hyp(fit(twice(t), k))
    lt0, left0, right0 = step_data(t, k, lk, dt, parent)
    prev = hyp(claim(t, c))

    def gather(f, info):
        i, li, bound = info
        return at_node(f, t, lt0, i, li, dt, bound)

    def combine0(lx, hx, ly, hy, lu, hu, lr, hr):
        def old(info, l, m):
            i, li, p = info
            return apply(many(prev, (i, li), (l[0], l[1]), (m[0], m[1])), p, l[2], m[2])
        l = old(left0, (x, lx, hx), (u, lu, hu))
        r0 = old(right0, (y, ly, hy), (r, lr, hr))
        f = proj(apply(many(law0, (t, lt0), (k, lk), (v, lv), (x, lx), (y, ly)), dt, parent, hyp(root(twice(t), k, v)), hx, hy), 0)
        e = proj(apply(many(law1, (t, lt0), (k, lk), (w, lw), (u, lu), (r, lr)), dt, parent, hyp(rhs(twice(t), k, w)), hu, hr), 1)
        return smooth.halve_le(derive(twice(v), twice(add(w, mul(suc(c), price))), f, e, l, r0))

    def load0(calls, ps):
        if not calls:
            return combine0(*ps)
        (val, f, info), *tail = calls
        return get(gather(f, info), val, lambda lv, hv: load0(tail, ps + [lv, hv]))
    result = load0([(x, supply0, left0), (y, supply0, right0), (u, supply1, left0), (r, supply1, right0)], [])
    rise = gens([t, c], intros([dt.f, prev.f], intro_all([(k, N), (v, suc(A)), (w, suc(H))],
        intros([parent.f, root(twice(t), k, v), rhs(twice(t), k, w)], result))))
    end = install_height(claim, base, rise)

    def finish(lc, claim0):
        pair = apply(many(claim0, (Z, proj(slots, 0)), (v, lv), (w, lw)), fits_zero(), hyp(root(N, Z, v)), hyp(rhs(N, Z, w)))
        return derive(v, add(w, mul(dmax, price)), pair, P.scale(price, below(c, dmax, lc)))
    out = intro_all([(v, suc(A)), (w, suc(H))], intros([root(N, Z, v), rhs(N, Z, w)], get(end, c, finish)))
    hs = [*first, f0[0], f0[2], f1[0], f1[2], issue]
    return gens([*rad, H, g2], intros(hs, out))


if __name__ == '__main__':
    init_blocks(sys.argv[1])
    emit_lk.finish(sys.argv[1], comparison())
