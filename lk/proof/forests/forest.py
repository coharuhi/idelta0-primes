"""Sum an indexed family of approximate dyadic trees. Every summand is bounded by the aggregate."""
from tree_blocks import *
import tree_blocks as B, collect as CL


def setup_forest(path):
    init_blocks(path)
    for name in 'Z O q m J Q N A g t k v w x y u r l a h b z T c G eq adj derive rad dmax top first slots'.split():
        globals()[name] = getattr(B, name)
    global n, amount, limit, guard, frm, cap
    n = V(1340)
    amount = mul(n, A)
    limit = suc(amount)
    cap = suc(A)
    frm = AC.frm
    guard = [*AC.guards[:6], LT(mul(AC.high, A), frm[1]), LE(n, AC.high)]
    S.q, S.c, S.room = n, A, amount
    CL.q, CL.c, CL.room = n, A, amount
    CL.j, CL.x, CL.v, CL.w = S.j, S.x, S.v, S.w
    CL.Z, CL.O, CL.fr = Z, O, guard
    CL.full, CL.small = limit, cap


def cell(a, t, k, v):
    return literal(182, [a, t, k], v)


def column(a):
    return lambda t, k, v: cell(a, t, k, v)


def row(t, k):
    return lambda a, v: cell(a, t, k, v)


def total0(t, k, v):
    return weights(n, A, row(t, k), v)


def hit(a, k):
    return literal(183, [a, k], W.Z)


def child_laws(a):
    return laws(column(a), lambda k: hit(a, k))


def all_laws():
    return Ball(a, n, child_laws(a))


def index_tests():
    return every([(t, suc(N)), (k, N)], [smooth.dy(t), fit(t, k)], AND(*S.single(row(t, k))))


def supply(inputs):
    dt, fits = hyp(smooth.dy(t)), hyp(fit(t, k))
    lt, lk = hyp(LT(t, suc(N))), hyp(LT(k, N))
    j, p, q0, w0 = vv(3402, 4)
    prv = inst(inputs, j, hyp(LT(j, n)))
    have, unique, _, _ = split(prv, 4)
    avail = at_node(have, t, lt, k, lk, dt, fits)
    exist = get(avail, v, lambda lv, hv: give(Bex(p, cap, cell(j, t, k, p)), v, lv, hv))
    same = apply(many(unique, (t, lt), (k, lk), (q0, hyp(LT(q0, cap))), (w0, hyp(LT(w0, cap)))), dt, fits)
    here = pair(intro_all([(j, n)], exist), intro_all([(j, n), (q0, cap), (w0, cap)], same))
    return intro_all([(t, suc(N)), (k, N)], intros([dt.f, fits.f], here))


def one_entry(f, facts):
    j, p, prev, cur, h0 = vv(1350, 5)

    def val(i, v):
        return S.scan(f, i, v)
    lp, lh0 = hyp(LT(p, cap)), hyp(LT(h0, n))

    def inv(t):
        return chain(LE(t, n), LT(h0, t), every([(cur, limit)], [val(t, cur)], LE(p, cur)))
    base = absurd(hyp(LT(h0, Z)), pa(5, h0), every([(cur, limit)], [val(Z, cur)], LE(p, cur)))
    begin = intros([LE(Z, n), LT(h0, Z)], base)
    more = hyp(LE(suc(j), n))
    lj = lt_le(at(D.gt, j), more)
    old = use(hyp(inv(j)), weak_lt(lj))
    lc = hyp(LT(cur, limit))

    def prior(lprev, hit):
        def calc(lx, item):
            step = apply(many(facts[5], (j, lj), (cur, lc), (prev, lprev), (x, lx)), hyp(val(suc(j), cur)), hit, item)

            def same0(e):
                term = rw(e, lambda a: f(a, p), hyp(f(h0, p)))
                same = apply(many(facts[1], (j, lj), (p, lp), (x, lx)), term, item)
                return derive(p, cur, same_le(same), pa(5, prev), same_le(flip(step)))
            earlier = use(inst(use(old, hyp(LT(h0, j))), prev, lprev), hit)
            low = derive(p, cur, earlier, pa(5, x), same_le(flip(step)))
            return cases(use(at(D.last, h0, j), hyp(LT(h0, suc(j)))), low, same0(hyp(EQ(h0, j))))
        return get(inst(facts[0], j, lj), x, calc)
    pr = get(at(facts[2], j), prev, prior)
    nxt = intros([more.f, LT(h0, suc(j))], intro_all([(cur, limit)], intro(val(suc(j), cur), pr)))
    final = apply(at(induction(j, inv(j), begin, nxt), n), pa(15, n), lh0)
    return intro_all([(h0, n), (p, cap)], intro(f(h0, p), final))


def prove():
    source = hyp(all_laws())
    typed0 = supply(source)
    assert typed0.f == index_tests()
    lk, lt = hyp(LT(k, N)), hyp(LT(t, suc(N)))
    dt, fit0 = hyp(smooth.dy(t)), hyp(fit(t, k))

    def col(t, k, lt, lk, dt, p):
        small = at_node(typed0, t, lt, k, lk, dt, p)
        return CL.rowfacts(row(t, k), *split(small))
    inputs = col(t, k, lt, lk, dt, fit0)

    def close(p):
        return intro_all([(t, suc(N)), (k, N)], intros([dt.f, fit0.f], p))
    have = get(at(inputs[2], n), w, lambda lw, hw: give(Bex(v, limit, total0(t, k, v)), w, lw, hw))
    avail = close(have)
    same = intro_all([(t, suc(N)), (k, N), (v, limit), (w, limit)], intros([dt.f, fit0.f], many(at(inputs[3], n), (v, hyp(LT(v, limit))), (w, hyp(LT(w, limit))))))
    entry = close(one_entry(row(t, k), inputs))
    print("first", W.proofs, flush=True)
    parent = hyp(fit(twice(t), k))
    _, left0, right0 = step_data(t, k, lk, dt, parent)
    plus = twice(t)
    doubled = use(at(smooth.dy_double(), t), dt)
    l2 = D.bounded_succ(le_le(derive(plus, high0(plus, k), pa(5, mul(plus, k))), parent))
    fs = [row(plus, k), row(t, left0[0]), row(t, right0[0])]
    rows = [col(plus, k, l2, lk, doubled, parent), *[col(t, i, lt, li, dt, p) for i, li, p in [left0, right0]]]

    def rule(e, vs):
        p, x, y = vs
        return [(twice(p), add(add(x, y), twice(e))), (add(x, y), add(twice(p), twice(e)))]
    j, r0 = V(3402), vv(3460, 3)
    given = split(inst(source, j, hyp(LT(j, n))), 4)[2]
    node = apply(many(given, (t, lt), (k, lk), *[(p, hyp(LT(p, cap))) for p in r0]), dt, parent)
    use0 = intro_all([(j, n), *[(p, cap) for p in r0]], node)
    one = CL.lift_all(fs, rows, use0, lambda t0, vs: rule(mul(t0, g), vs), lambda vs: rule(g, vs))
    val = many(one, *[(p, hyp(LT(p, limit))) for p in [v, x, y]])
    hit = intro_all([(t, suc(N)), (k, N), (v, limit), (x, limit), (y, limit)], intros([dt.f, parent.f], val))
    assert [avail.f, same.f, hit.f] == typed(total0, N, amount, mul(n, g))
    return gens([*frm, n, N, A, g], intros([*guard, source.f], pack(typed0, avail, same, hit, entry)))


if __name__ == '__main__':
    setup_forest(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
