"""Read each aligned block at its left endpoint, even in a proper prefix of the cube."""
from top_layout import *
from word_data import indicator


def flag(y):
    return tagged(330, [y], W.Z)


def blocks(n, loc, T):
    i = V(841)
    return lambda t, k, v: Bex(i, suc(n), AND(loc(i, t), T(i, mul(t, k), v)))


def block_formula(node, u, s, f, F):
    t, k, v, w, x, y = vv(1310, 6)
    idx = [(t, suc(u)), (k, u)]
    cap = suc(s)
    box = [dy(t), LE(mul(t, suc(k)), u)]
    parent = [dy(t), LE(mul(twice(t), suc(k)), u), node(twice(t), k, v), node(t, twice(k), x), node(t, suc(twice(k)), y)]
    return conj(every(idx, box, Bex(v, cap, node(t, k, v))),
          every([*idx, *ran([v, w], cap)], [*box, node(t, k, v), node(t, k, w)], EQ(v, w)),
          every([*idx, *ran([v, x, y], cap)], parent, pairlaw(v, x, y, f)),
          every([(k, u), (v, cap)], [node(W.O, k, v)], indicator(F(k), v, s)))


def prove():
    N, A, n, M, u, s, f = fs = vv(845, 7)
    t, k, v, w, x, y = vv(1310, 6)
    i, j = vv(841, 2)
    loc = lambda i, d: position(A, i, d)
    node = blocks(n, loc, entry)
    hs = [*clock_terms(N, A, n, M), LE(u, M), smalltree(n, M, s, f, loc, entry, flag)]
    unit, full, once, step, size, end, limit, cube = map(hyp, hs)
    have, same, average, _, initial = split(cube, 5)
    pa0 = le_lt(pa(5, n), split(end, 3)[1])
    cover = law(previous('mask_cover'), N, A, M, n, pa0, unit, full, once, step, size, end)
    cap = suc(s)
    idx = [(t, suc(u)), (k, u)]
    lt, lk, lv, lw, lx, ly, dt, fit = map(hyp, [LT(t, suc(u)), LT(k, u), *[LT(a, cap) for a in [v, w, x, y]], dy(t), LE(mul(t, suc(k)), u)])
    pt = proj(dt, 0)
    room = le_le(last_le(lt), limit)

    def read_at(t, k, v, bound, form):  # recover an entry at a specified mask index
        level = split(form, 3)
        idx0 = D.data(level[1])[0]

        def take(_, g):
            mark, record = split(g)
            _, li, cell = split(mark, 3)
            equality = law(once, t, under(le_le(bound, size)), i, li, idx0, level[1], cell, level[2])
            return rw(equality, lambda a: entry(a, mul(t, k), v), record)
        return get(hyp(node(t, k, v)), i, take)

    def base(d, p, lt, where):
        return lt_le(D.mul_l(p, at(D.gt, lt)), le_le(where, limit))
    pos = base(t, pt, k, fit)

    def with_index(fn):
        def read_last(e):
            return fn(n, at(D.gt, n), rw(flip(e), lambda y: loc(n, y), end))
        return with_le(room, lambda sm: get(law(cover, t, sm, dt), j,
                     lambda lj, data: fn(j, lt_trans(lj, at(D.gt, n)), data)), read_last)

    def supply(j, lj, mark):
        def choose0(bound, p):
            return give(Bex(v, cap, node(t, k, v)), v, bound, give(node(t, k, v), j, lj, pair(mark, p)))
        return get(law(have, j, lj, mul(t, k), pos), v, choose0)
    total0 = intro_all(idx, intros([dt.f, fit.f], with_index(supply)))

    def single(j, lj, mark):
        return law(same, j, lj, mul(t, k), pos, v, lv, w, lw, read_at(t, k, v, room, mark), read_at(t, k, w, room, mark))
    unique = intro_all([*idx, *ran([v, w], cap)], intros([dt.f, fit.f, node(t, k, v), node(t, k, w)], with_index(single)))
    parent = hyp(LE(mul(twice(t), suc(k)), u))
    a, b = twice(k), suc(twice(k))
    big = le_le(setup_normal()[2](twice(t), mul(twice(t), suc(k)), pa(5, mul(twice(t), k))), le_le(parent, limit))
    small = lt_le(add_pos_left(t, pt), big)
    right0 = setup_normal()[1](parent, mul(t, suc(b)), u)
    left0 = le_le(D.times_l(pt, weak_lt(at(D.gt, b))), right0)
    leftpoint = base(t, pt, a, left0)
    rightpoint = base(t, pt, b, right0)

    def children(lj, mark):
        _, li, cell = split(mark, 3)
        next0 = pair(dbl(t, dt), law(step, t, lt_le(small, size), j, li, dt, cell))
        root = read_at(twice(t), k, v, big, next0)
        exact = rw(eq(mul(twice(t), k), mul(t, a)), lambda p: entry(suc(j), p, v), root)
        edge = law(previous('block_flip'), M, k, t, dt)
        return law(average, j, lj, t, small, mul(t, a), leftpoint, mul(t, b), rightpoint, v, lv, x, lx, y, ly,
                   mark, edge, exact, read_at(t, a, x, weak_lt(small), mark), read_at(t, b, y, weak_lt(small), mark))
    price = get(law(cover, t, small, dt), j, children)
    out = intro_all([*idx, *ran([v, x, y], cap)],
          intros([dt.f, parent.f, node(twice(t), k, v), node(t, a, x), node(t, b, y)], price))
    at1 = pack(Y.dy_one(), pa0, unit)
    first = read_at(W.O, k, v, use(pa(7, M), proj(proj(end, 0), 0)), at1)
    init = law(initial, k, lt_le(lk, limit), v, lv, rw(Y.one_l(k), lambda z: entry(W.Z, z, v), first))
    leaves = intro_all([(k, u), (v, cap)], intro(node(W.O, k, v), init))
    result = pack(total0, unique, out, leaves)
    assert result.f == block_formula(node, u, s, f, flag)
    return gens(fs, intros(hs, result))


if __name__ == '__main__':
    run(prove)
