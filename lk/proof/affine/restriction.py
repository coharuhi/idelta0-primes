"""Restrict a dyadic tree to each consecutive section. The section root is an actual node of the original tree."""
from section_sum import *
import section_sum as SS, descend as Desc


def init_restrict(path):
    init_sections(path)
    for name in 'Z O N A g t k v w x y u r l a h b z T c G eq adj derive frm guard cap room limit slots M total dm pm pn prod dtot ptot'.split():
        globals()[name] = getattr(SS, name)
    global i, d0, li
    i, d0 = vv(1511, 2)
    li = hyp(LT(i, N))


def shift(d, k):
    return add(mul(d, i), k)


def part(t, k, v):
    return Bex(d0, suc(M), AND(EQ(mul(t, d0), M), root(t, shift(d0, k), v)))


def local(k):
    return mark(shift(M, k))


def ratio(t, p1, p2, dt):
    e = trans(p1, flip(p2))

    def side(e):
        return cancel_times(proj(dt, 0), same_le(e))
    return D.anti(side(e), side(flip(e)))


def prove():
    world = hyp(conj(*typed(root, total, A, g), leaves(root, total, A, mark)))
    av, one, rule, leaf = split(world, 4)
    lt, lk, dt = hyp(LT(t, suc(M))), hyp(LT(k, M)), hyp(smooth.dy(t))
    fits = hyp(LE(mul(t, suc(k)), M))
    parent = hyp(LE(mul(twice(t), suc(k)), M))
    sub = apply(at(Desc.divide(smooth.dy_half()), t, M), D.from_succ(t, M, lt), dt, dm)
    m0 = adj(D.factor(pn, M), M, total)
    tall = D.bounded_succ(le_le(D.from_succ(t, M, lt), m0))

    def address(t, d, eq0, dt, fit):
        label = shift(d, k)
        inside = derive(mul(t, suc(label)), total, P.scale(i, same_le(eq0)), fit, P.scale(M, D.discard(i, N, li)))
        low = lt_le(at(D.gt, label), le_le(D.factor(proj(dt, 0), suc(label)), inside))
        return low, inside

    def extract(t, k, v, dt, d, e, p):
        def value(lh, body):
            tag, val = split(body)
            return rw(ratio(t, tag, e, dt), lambda a: root(t, shift(a, k), v), val)
        return get(p, h, value)
    jt = [(t, suc(M)), (k, M)]

    def terms(zs):
        return [(p, hyp(LT(p, cap))) for p in zs]

    def wrap(zs, fit, p):
        return intro_all([*jt, *[(z, cap) for z in zs]], intros([dt.f, fit.f], p))

    def supply(ld, e):
        li0, fit = address(t, r, e, dt, fits)
        have = at_node(av, t, tall, shift(r, k), li0, dt, fit)
        return get(have, v, lambda lv, item: intro_exists(Bex(v, cap, part(t, k, v)), [(v, lv), (r, ld)], pair(e, item)))
    have = wrap([], fits, get(sub, r, supply))

    def same(ld, e):
        li0, fit = address(t, r, e, dt, fits)
        unique = apply(many(one, (t, tall), (shift(r, k), li0), *terms([v, w])), dt, fit)

        def get0(v):
            return extract(t, k, v, dt, r, e, hyp(part(t, k, v)))
        return apply(unique, get0(v), get0(w))
    unique = wrap([v, w], fits, intros([part(t, k, v), part(t, k, w)], get(sub, r, same)))
    twice0 = twice(t)
    d2 = use(at(smooth.dy_double(), t), dt)

    def step(ld, term):
        e, parent0 = split(term)
        li0, fit = address(twice0, r, e, d2, parent)
        then = apply(many(rule, (t, tall), (shift(r, k), li0), *terms([v, x, y])), dt, fit, parent0)
        child = twice(r)
        tag = trans(eq(mul(t, child), mul(twice0, r)), e)

        def right0(index, actual, value):
            val = extract(t, index, value, dt, child, tag, hyp(part(t, index, value)))
            return rw(eq(shift(child, index), actual), lambda j: root(t, j, value), val)
        f = twice(shift(r, k))
        return apply(then, right0(twice(k), f, x), right0(suc(twice(k)), suc(f), y))
    needed = [part(twice0, k, v), part(t, twice(k), x), part(t, suc(twice(k)), y)]
    advance = wrap([v, x, y], parent, intros(needed, get(hyp(needed[0]), r, step)))
    high = lt_le(adj_lt(D.add_l(mul(M, i), lk), shift(M, k), mul(M, suc(i))), adj(P.scale(M, D.discard(i, N, li)), mul(M, suc(i)), total))
    first = extract(O, k, v, smooth.dy_one(), M, smooth.one_l(M), hyp(part(O, k, v)))
    lv = hyp(LT(v, cap))
    info = use(many(leaf, (shift(M, k), high), (v, lv)), first)
    bottom = intro_all([(k, M), (v, cap)], intro(part(O, k, v), info))
    laws0 = pack(have, unique, advance, bottom)
    assert laws0.f == conj(*typed(part, M, A, g), leaves(part, M, A, local))
    end = eq(shift(O, Z), i)
    real = root(M, i, v)
    inside = part(M, Z, v)
    one0 = extract(M, Z, v, dm, O, pa(10, M), hyp(inside))
    out = rw(end, lambda j: root(M, j, v), one0)
    back = give(inside, O, D.bounded_succ(use(pa(7, M), pm)), pair(pa(10, M), rw(flip(end), lambda j: root(M, j, v), hyp(real))))
    equal = intro_all([(v, cap)], pair(intro(inside, out), intro(real, back)))
    return gens([N, M, A, g], intros([slots.f, dm.f, world.f], intro_all([(i, N)], pair(laws0, equal))))


def adj_lt(p, x, y):
    a, b = D.data(p)
    return H(eq(b, y), L(eq(a, x), p))


if __name__ == '__main__':
    init_restrict(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
