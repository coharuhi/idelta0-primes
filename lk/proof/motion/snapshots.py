"""A bounded record for the leaf, the common root, and the sixteen local readings."""
from path_vertex import *


def snapshot_sizes(x, c, values):
    return [*ran(values[:2], suc(c)), *sizes(x, c, values[2:])]


def snapshot(x, u, c, y, values, loc=mask_at, T=entry, frm=None):
    v, r, *vs = values
    data = conj(*readings(x, c, components(u, y, loc, T), vs, frm))
    return conj(T(W.Z, y, v), T(row(x), W.Z, r), data)


def records(x, u, c, loc=mask_at, T=entry, frm=None):
    y = V(1360)
    a, b = vv(1361, 18), vv(1380, 18)
    pos, other = snapshot_sizes(x, c, a), snapshot_sizes(x, c, b)

    def data(vals):
        return snapshot(x, u, c, y, vals, loc, T, frm)
    return [Ball(y, u, nested(pos, data(a))),
            every([(y, u), *pos, *other], [data(a), data(b)], conj(*map(EQ, a, b)))]


def prove():
    x, u, c, e, r = vs = vv(1400, 5)
    y = V(1360)
    a, b = vv(1361, 18), vv(1380, 18)
    A, B = snapshot_sizes(x, c, a), snapshot_sizes(x, c, b)
    n = row(x)
    hs = cube_hs(x, u, c, e, r)
    known = list(map(hyp, hs))
    pos = proj(known[0], 0)
    full, one = known[4:6]
    supplied = law(previous('signed_rows'), *frame(), *vs, *known)
    part = split(supplied, 5)[-1]
    ly = hyp(LT(y, u))
    there, agree, _ = split(inst(part, y, ly), 3)
    leaf = [(W.Z, at(D.zgt, n)), (y, ly)]
    top = [(n, at(D.gt, n)), (W.Z, pos)]

    def have(lv, v):
        def read(lr, r0):
            def take(*ar):
                *ls, data = ar
                return join_ex(A, pack(v, r0, data), lv, lr, *ls)
            return wrap_ex(there, a[2:], take)
        return get(many(full, *top), a[1], read)
    total = intro_all([(y, u)], get(many(full, *leaf), a[0], have))
    before, after = [hyp(snapshot(x, u, c, y, vals)) for vals in (a, b)]
    left, right = split(before, 3), split(after, 3)
    low, high = slots0(A), slots0(B)

    def same(i, place):
        return apply(many(one, *place, low[i], high[i]), left[i], right[i])
    tail = apply(many(agree, *low[2:], *high[2:]), left[2], right[2])
    single = intro_all([(y, u), *A, *B], intros([before.f, after.f], pack(same(0, leaf), same(1, top), tail)))
    for p, f in zip((total, single), records(x, u, c)):
        distinguish(p.f, f)
    return gens([*frame(), *vs], intros(hs, pair(total, single)))


if __name__ == '__main__':
    run(prove)
