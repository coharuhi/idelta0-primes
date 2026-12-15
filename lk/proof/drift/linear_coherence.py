"""One positive and one zero component. Move a mean through consecutive partial shears and flips."""
from linear_instance import *
from motion_paths import symmetric_flip
from locations import branch
from advance import or2


def coherent(x, u, c, D0, i, have, path):
    j = V(1701)
    y, z, h, d = V(1754), V(1755), V(1744), V(1707)
    a, b, p, r = vs = vv(1750, 4)
    L = path_length(x, i)
    first, steps = split(path)
    cap = suc(mul(c, D0))
    ly, lz = hyp(LT(y, u)), hyp(LT(z, u))
    if i < 4:
        lh, lj = hyp(LT(h, u)), hyp(LT(j, L))
        idx = [(j, L), (y, u), (z, u), (h, u)]
        conditions = [path_vertex(x, u, i, j, y, h), path_vertex(x, u, i, suc(j), z, h)]
        src, dest = map(hyp, conditions)
    else:
        j = W.Z
        h = y
        lh, lj = ly, pa(6)
        idx = [(y, u), (z, u), (d, u)]
        conditions = [mask_at(num(i - 4), d), change(u, d, y, z)]
        src = at(first, y)
        moved = symmetric_flip(u, d, y, z, hyp(conditions[1]))
        switched = give(lower_flip(u, i - 4, z, y), d, hyp(LT(d, u)), pair(hyp(conditions[0]), moved))
        mask = path_vertex(x, u, i, suc(j), z, y)
        dest = or2(W.expr[mask][1], pair(eq(suc(j), W.O), switched))
    tests = [rail_value(c, D0, num(i), j, W.Z, y, a), EQ(b, W.Z), rail_value(c, D0, num(i), suc(j), W.Z, z, p), EQ(r, W.Z)]
    short = [lt_trans(lj, at(D.gt, L)), add_lt(lj, W.O)]
    v = V(1659)

    def at_vertex(lv, node):
        def exact(t):
            point = [(y, ly), (z, lz)][t]
            val = vs[2 * t]
            source = inst(steps, [j, suc(j)][t], short[t])
            leaf = split(source, 4)[-1]
            return law(leaf, *point, h, lh, v, lv, val, hyp(LT(val, cap)), [src, dest][t], node, hyp(tests[2 * t]))
        left = trans(exact(0), flip(exact(1)))
        right = trans(hyp(tests[3]), flip(hyp(tests[1])))
        return combine(P.both(left, right, add), pa(3, p, b))
    proof = get(law(have, W.Z, at(D.zgt, row(x)), h, lh), v, at_vertex)
    return intro_all([*idx, *ran(vs, cap)], intros([*conditions, *tests], proof))


def weaken_charge(form, fee):
    p, q = split(form)
    le = plus_bounds(fee, fee)
    return pair(*(le_le(pr, D.plus_l(W.expr[D.data(pr)[0]][1], le)) for pr in [p, q]))


def signed_laws(n, u, C, e, fee, path, T):
    k, y, l, r, a, b, d = vv(3302, 7)
    w = V(1705)
    cap = suc(C)
    have, step, top, _ = split(path, 4)
    idx = [(k, n), (y, u), (l, u), (r, u), *ran([a, b, d], cap)]
    points = [(k, suc(n)), (y, u)]
    terms = [branch(n, u, mask_at, k, y, l, r), T(suc(k), y, a), T(k, l, b), T(k, r, d)]
    pr = apply(many(step, *slots0(idx)), *map(hyp, terms))
    local = intro_all(idx, intros(terms, weaken_charge(pr, fee)))
    zero = EQ(a, W.Z)
    empty = intro_all(points, give(Bex(a, cap, zero), W.Z, at(D.zgt, C), refl(W.Z)))
    vals = [EQ(v, W.Z) for v in [a, b, d]]
    twice0 = twice(W.Z)
    low = D.in_sum(twice0, twice(e))
    result = pair(low, low)
    for i, eq0 in enumerate(vals):
        value = [a, b, d][:i] + [W.Z] * (3 - i)
        result = rw(flip(hyp(eq0)), lambda z: pairlaw(*value[:i], z, *value[i + 1:], e), result)
    empty_step = intro_all(idx, intros([terms[0], *vals], result))
    same = trans(hyp(vals[0]), flip(hyp(vals[1])))
    fixed = intro_all([(y, u), (w, u), *ran([a, b], cap)], intros(vals[:2], same))
    return pack(have, local, top, empty, empty_step, fixed)


def mean_hs(x, u, c, e, r, D0, f):
    return [*move_rules(x, u, c, e, r, D0, f), LE(mul(c, f), mul(D0, e))]


def prove(paths):
    setup_arrays()
    x, u, c, e, r, D0, f = vs = vv(1650, 7)
    hs = mean_hs(*vs)
    facts = list(map(hyp, hs))
    ready = law(paths, *frame(), *vs, *facts[:-1])
    j = V(1701)
    out = []
    for i, path in enumerate(split(ready, 8)):
        out.append(coherent(x, u, c, D0, i, facts[4], path))
        point = (j, suc(path_length(x, i)))
        data = inst(proj(path, 1), j, hyp(LT(*point)))

        def T(k, y, v):
            return rail_value(c, D0, num(i), j, k, y, v)
        signed = signed_laws(row(x), u, mul(c, D0), mul(D0, e), facts[-1], data, T)
        out.append(intro_all([point], signed))
    return gens([*frame(), *vs], intros(hs, pack(*out)))


if __name__ == '__main__':
    certify(prove)
