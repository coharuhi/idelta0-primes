"""Collapse sections of width M. Only the number N of sections needs to be short."""
from short_tree import *
import short_tree as ST
from advance_rank import mult


def init_sections(path):
    prepare(path)
    for name in 'Z O N A g t k v w x y u r l a h b z T c G eq adj derive frm guard cap room limit slots'.split():
        globals()[name] = getattr(ST, name)
    global M, total, dm, pm, pn, prod, dtot, ptot
    M = V(1510)
    total = mul(N, M)
    dm = hyp(smooth.dy(M))
    pm, pn = proj(dm, 0), proj(slots, 0)
    prod = smooth.products()
    dtot = mult(prod, slots, dm)
    ptot = proj(dtot, 0)


def upper0(t, k, v):
    return root(mul(t, M), k, v)


def lift_upper(data):
    av, one, step = split(data, 3)
    lt, lk, dt = hyp(LT(t, suc(N))), hyp(LT(k, N)), hyp(smooth.dy(t))
    fits = hyp(LE(mul(t, suc(k)), N))
    parent = hyp(LE(mul(twice(t), suc(k)), N))
    width = mul(t, M)
    wt = D.bounded_succ(adj(P.scale(M, D.from_succ(t, N, lt)), width, total))
    ki = lt_le(lk, adj(D.factor(pm, N), N, total))
    side = mult(prod, dt, dm)
    fit0 = adj(P.scale(M, fits), mul(width, suc(k)), total)
    jt = [(t, suc(N)), (k, N)]

    def terms(zs):
        return [(p, hyp(LT(p, cap))) for p in zs]

    def wrap(zs, fit, p):
        return intro_all([*jt, *[(z, cap) for z in zs]], intros([dt.f, fit.f], p))
    have = wrap([], fits, at_node(av, width, wt, k, ki, side, fit0))
    same = wrap([v, w], fits, apply(many(one, (width, wt), (k, ki), *terms([v, w])), side, fit0))
    big = adj(P.scale(M, parent), mul(twice(width), suc(k)), total)
    rule = apply(many(step, (width, wt), (k, ki), *terms([v, x, y])), side, big)

    def case0(s):
        return IF(root(s, k, v), W.expr[rule.f][2])
    fixed = rw(eq(twice(width), mul(twice(t), M)), case0, rule)
    incr = wrap([v, x, y], parent, fixed)
    return pack(have, same, incr)


def map0(t, v):
    tag, args = PN.locate(t)
    if tag == 180 and len(args) == 2:
        return upper0(*args, v)
    return R(t, v)


def section(i, v):
    return root(M, i, v)


def prove():
    whole = hyp(conj(*typed(root, total, A, g)))
    up = lift_upper(whole)
    assert up.f == conj(*typed(upper0, N, A, g))
    final = at(expand.copy('short_tree', map0), *frm, N, A, g)
    rule = apply(final, *map(hyp, guard), slots, up)

    def statements(a):
        def row(i, v):
            return root(a, i, v)
        exact = add(Z, mul(N, v))
        slack = mul(mul(N, N), g)
        bounds = AND(LE(exact, add(w, slack)), LE(w, add(exact, slack)))
        return conj(AND(*S.single(row)), Bex(S.x, limit, weights(N, A, row, S.x)),
            every([(v, cap), (w, limit)], [root(total, Z, v), weights(N, A, row, w)], bounds))
    clean = rw(smooth.one_l(M), statements, rule)
    return gens([*frm, N, M, A, g], intros([*guard, slots.f, dm.f, whole.f], clean))


if __name__ == '__main__':
    init_sections(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
