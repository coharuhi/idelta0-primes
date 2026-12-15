"""For a short dyadic number of leaves, compare the exact short total with the approximate root."""
from tree_blocks import *
import tree_blocks as B


def prepare(path):
    init_blocks(path)
    for name in 'Z O q m J Q N A g t k v w x y u r l a h b z T c G eq adj derive rad dmax top first slots'.split():
        globals()[name] = getattr(B, name)
    global frm, guard, cap, room, limit
    frm = AC.frm
    guard = [*AC.guards[:6], LT(mul(AC.high, A), frm[1]), LE(N, AC.high)]
    cap = suc(A)
    room = mul(N, A)
    limit = suc(room)
    S.q, S.c, S.room = N, A, room


def dy_induction(prop, one, step):
    j, s, p = vv(1500, 3)

    def inv(j):
        return every([(s, j)], [smooth.dy(s)], prop(s))
    impossible = absurd(hyp(LT(s, Z)), pa(5, s), prop(s))

    def wrap(j, proof):
        return intro_all([(s, j)], intro(smooth.dy(s), proof))
    begin = wrap(Z, impossible)
    old = hyp(inv(j))
    ds = hyp(smooth.dy(s))

    def at_last(eq0):
        def start(e):
            return rw(e, prop, one)

        def bigger(gt):
            def half(lp, e):
                dp = use(at(smooth.dy_half(), p), rw(flip(e), smooth.dy, ds))
                less = H(e, add_pos_left(p, proj(dp, 0)))
                known = use(inst(old, p, H(eq0, less)), dp)
                return rw(e, prop, apply(at(step, p), dp, known))
            return get(smooth.is_even(ds, gt), p, half)
        return with_le(use(pa(7, s), proj(ds, 0)), bigger, start)
    test = hyp(LT(s, suc(j)))
    out = cases(use(at(D.last, s, j), test), use(inst(old, s, hyp(LT(s, j))), ds), at_last(hyp(EQ(s, j))))
    return induction(j, inv(j), begin, wrap(suc(j), out))


def prove():
    data = hyp(conj(*typed(root, N, A, g)))
    av, one, step = split(data, 3)
    dt = smooth.dy_one()
    lt0 = D.bounded_succ(use(pa(7, N), proj(slots, 0)))

    def f(k, v):
        return root(O, k, v)
    j, p, c0, c1 = vv(3402, 4)
    lj = hyp(LT(j, N))
    fits = left(flip(smooth.one_l(suc(j))), D.discard(j, N, lj))
    leaf = get(at_node(av, O, lt0, j, lj, dt, fits), p, lambda lp, a: give(Bex(p, cap, f(j, p)), p, lp, a))
    have = intro_all([(j, N)], leaf)
    vs = [(j, N), (c0, cap), (c1, cap)]
    same = apply(many(one, (O, lt0), *[(z, hyp(LT(z, b))) for z, b in vs]), dt, fits)
    unique = intro_all(vs, same)
    supply, only, zero, advance = S.prefix(f, list(map(hyp, guard)), have, unique)

    def scan(t, v):
        return S.scan(f, t, v)
    fields = [(k, N), (v, cap), (u, limit), (w, limit)]
    lk, lv, lu, lw = [hyp(LT(z, b)) for z, b in fields]

    def hs(t):
        return [fit(t, k), root(t, k, v), scan(low(t, k), u), scan(high0(t, k), w)]

    def bounds(t, v, u, w):
        cost = mul(mul(t, t), g)
        exact = add(u, mul(t, v))
        return AND(LE(exact, add(w, cost)), LE(w, add(exact, cost)))

    def prop(t):
        return every(fields, hs(t), bounds(t, v, u, w))

    def wrap(t, p):
        return intro_all(fields, intros(hs(t), p))

    def bound_pair(t, left0, right0):
        l0, r0 = split(hyp(bounds(t, v, u, w)))
        return pair(derive(*reversed(D.data(l0)), *left0), derive(*reversed(D.data(r0)), *right0))
    _, item, start, end = map(hyp, hs(O))
    prev = rw(smooth.one_l(k), lambda p: scan(p, u), start)
    now = rw(smooth.one_l(suc(k)), lambda p: scan(p, w), end)
    eq0 = apply(many(advance, (k, lk), (w, lw), (u, lu), (v, lv)), now, prev, item)
    init = wrap(O, bound_pair(O, [same_le(flip(eq0)), pa(5, g)], [same_le(eq0), pa(5, g)]))
    dt = hyp(smooth.dy(t))
    parent, item, start, end = map(hyp, hs(twice(t)))
    lt, left0, right0 = step_data(t, k, lk, dt, parent)
    old = hyp(prop(t))

    def ask(info):
        i, li, fit0 = info
        return at_node(av, t, lt, i, li, dt, fit0)
    mid = high0(t, left0[0])

    def calc(lx, hx, ly, hy, lr, hr):
        def part(info, value, lval, left1, ll, sl, right1, rl, sr):
            i, li, fit0 = info
            member = hx if value == x else hy
            a = W.expr[sl.f][6]
            b = W.expr[sr.f][6]
            pl = rw(eq(a, low(t, i)), lambda e: scan(e, left1), sl)
            pr = rw(eq(b, high0(t, i)), lambda e: scan(e, right1), sr)
            return split(apply(many(old, (i, li), (value, lval), (left1, ll), (right1, rl)), fit0, member, pl, pr))
        left1, left2 = part(left0, x, lx, u, lu, start, r, lr, hr)
        right1, right2 = part(right0, y, ly, r, lr, hr, w, lw, end)
        up, down = split(apply(many(step, (t, lt), (k, lk), (v, lv), (x, lx), (y, ly)), dt, parent, item, hx, hy))
        slack = P.scale(twice(mul(t, g)), use(pa(7, t), proj(dt, 0)))
        return bound_pair(twice(t), [left1, right1, P.scale(t, up), slack], [left2, right2, P.scale(t, down), slack])
    nxt = get(ask(left0), x, lambda *xs: get(ask(right0), y, lambda *ys: get(at(supply, mid), r, lambda *rs: calc(*xs, *ys, *rs))))
    rule = gen(t, intros([dt.f, old.f], wrap(twice(t), nxt)))
    current = use(inst(at(dy_induction(prop, init, rule), suc(N)), N, at(D.gt, N)), slots)
    print("all", W.proofs, flush=True)
    root0 = hyp(root(N, Z, v))
    last = hyp(scan(N, w))

    def use0(lu, mark):
        first = rw(flip(pa(9, N)), lambda a: scan(a, u), mark)
        final = rw(eq(N, high0(N, Z)), lambda a: scan(a, w), last)
        val = apply(many(current, (Z, proj(slots, 0)), (v, lv), (u, lu), (w, lw)), fits_zero(), root0, first, final)
        return rw(use(inst(zero, u, lu), mark), lambda a: bounds(N, v, a, w), val)
    ans = get(at(supply, Z), u, use0)
    best = intro_all([(v, cap), (w, limit)], intros([root0.f, last.f], ans))
    return gens([*frm, N, A, g], intros([*guard, slots.f, data.f], pack(pair(have, unique), at(supply, N), best)))


if __name__ == '__main__':
    prepare(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
