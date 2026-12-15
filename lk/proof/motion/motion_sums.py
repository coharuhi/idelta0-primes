"""Path-prefix trees for the eight corrected potentials and the variance."""
from scalar_thresholds import *


def path_tag(i, s, j, k, y, t, v):
    return tagged(242 + 2 * i + s, [j, k, y, t], v)


def path_node(q, c, D0, i, s, j, k, y, v, bank=path_tag, frm=None):
    return evaluate(cut_limit(q, c), D0, lambda k, y, t, w: bank(i, s, j, k, y, t, w), k, y, v, frm)


def path_input(q, x, u, c, D0, f, i, s, j, loc=mask_at, T=entry, bank=path_tag, frm=None):
    def H(t, y):
        return motion_cut(x, u, c, i, s, j, y, t, loc, T, frm)

    def F(k, y, t, v):
        return bank(i, s, j, k, y, t, v)
    return test_row(row(x), u, cut_limit(q, c), D0, f, loc, H, F)


def input_stream(q, x, u, c, D0, f, loc=mask_at, T=entry, bank=path_tag, frm=None):
    j = V(1701)
    return [Ball(j, suc(path_length(x, i)), AND(*(path_input(q, x, u, c, D0, f, i, s, j, loc, T, bank, frm) for s in [0, 1]))) for i in range(9)]


def motion_hs(q, x, u, c, e, r, D0, f, loc=mask_at, T=entry, bank=path_tag, frm=None):
    n = row(x)
    return [LE(num(12), q), LE(x, rep(q, 3)), *cube_hs(x, u, c, e, r, loc, T),
        *guards(cut_limit(q, c), D0)[-2:], *input_stream(q, x, u, c, D0, f, loc, T, bank, frm)]


def specialize_at(x, u, c, i, s, j):
    def edit(t, v):
        tag, args = locate(t)
        if tag == 240 and len(args) == 2:
            return motion_cut(x, u, c, i, s, j, args[1], args[0])
        if tag == 241 and len(args) == 3:
            return path_tag(i, s, j, *args, v)
        return R(t, v)
    # The four parameters internal to the old proof have to stay distinct from
    # the frame of the new predicate until specialization.
    return expand.copy('scalar_thresholds', edit, lambda a: a + 264 if 1200 <= a < 1204 else a)


def prove(snapshots, cuts, heights):
    setup_arrays()
    q, x, u, c, e, r, D0, f = vs = vv(1470, 8)
    n = row(x)
    j = V(1701)
    y, z, t, a = vv(1480, 4)
    Q = cut_limit(q, c)
    cap = suc(mul(Q, D0))
    hs = motion_hs(*vs)
    low, small, *given = map(hyp, hs)
    cube0, frame0, inputs = given[:-11], given[-11:-9], given[-9:]
    presence = law(snapshots, *frame(), x, u, c, e, r, *cube0)
    full, one = split(presence)
    pos = proj(cube0[0], 0)
    initial = [*cube0[8:14], *frame0]
    comp = split(law(cuts, *frame(), x, u, c, *cube0[:4], one), 9)
    price, bounds = split(law(heights, q, x, c, low, small))
    values = vv(1361, 18)
    idx = snapshot_sizes(x, c, values)
    prices = split(many(bounds, *slots0(idx)), 9)
    ly, lz, la = map(hyp, [LT(y, u), LT(z, u), LT(a, cap)])
    data = hyp(snapshot(x, u, c, z, values))

    def make(i):
        start, link = split(comp[i])
        step = (j, suc(path_length(x, i)))
        old = inst(inputs[i], j, hyp(LT(*step)))
        path = hyp(path_vertex(x, u, i, j, y, z))
        compare = apply(many(at(link, j), (y, ly), (z, lz), *slots0(idx)), path, data)

        def side0(s):
            ref = at(specialize_at(x, u, c, i, s, j), *frame(), n, u, Q, D0, f)
            for pr in [*initial, pos, proj(old, s)]:
                distinguish(-W.expr[ref.f][1], pr.f)
                ref = use(ref, pr)
            entire, step0, top, _, leaf = split(ref, 5)
            entry0 = path_node(q, c, D0, i, s, j, W.Z, y, a)
            cut = V(1460)
            valid = intro_all([(cut, Q)], proj(at(compare, cut), s))
            cost = proj(prices[i], s)
            value = amount(i, s, values)
            exact = law(leaf, y, ly, value, under(cost), valid, a, la, hyp(entry0))
            exact = trans(exact, pa(12, value, D0))
            end = intro_all([(y, u), (z, u), *idx, (a, cap)], intros([path.f, data.f, entry0], exact))
            return pack(entire, step0, top, end)
        both = pair(side0(0), side0(1))
        print('path', i, W.total_lines, flush=True)
        return pair(start, intro_all([step], both))
    out = pack(price, full, *map(make, range(9)))
    return gens([*frame(), *vs], intros(hs, out))


if __name__ == '__main__':
    certify(prove)
