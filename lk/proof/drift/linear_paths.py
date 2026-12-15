"""Recover a scaled mean at the vertex reached by each path prefix."""
from section_objects import *
from bitappend import equiv
from scalar_thresholds import test_row, evaluate


def moved_test(x, u, c, i, j, y, t, loc=mask_at, A=entry):
    h, b = vv(1620, 2)
    return Bex(h, u, AND(path_vertex(x, u, i, j, y, h, loc), Bex(b, suc(c), AND(A(W.Z, h, b), LT(t, b)))))


def rail(a, j, k, y, t, v):
    return tagged(296, [a, j, k, y, t], v)


def rail_value(c, D0, a, j, k, y, v, bank=rail, frm=None):
    return evaluate(c, D0, lambda k, y, t, v: bank(a, j, k, y, t, v), k, y, v, frm)


def rail_inputs(x, u, c, D0, f, loc=mask_at, A=entry, bank=rail):
    j = V(1701)

    def row0(i):
        def query(t, y):
            return moved_test(x, u, c, i, j, y, t, loc, A)

        def T(k, y, t, v):
            return bank(num(i), j, k, y, t, v)
        return Ball(j, suc(path_length(x, i)), test_row(row(x), u, c, D0, f, loc, query, T))
    return list(map(row0, range(8)))


def move_rules(x, u, c, e, r, D0, f):
    return [*base_rules(x, u, c, e, r), *guards(c, D0), *rail_inputs(x, u, c, D0, f)]


def threshold_source(x, u, c, i, j):
    def edit(t, v):
        tag, args = locate(t)
        if tag == 240 and len(args) == 2:
            return moved_test(x, u, c, i, j, args[1], args[0])
        if tag == 241 and len(args) == 3:
            return rail(num(i), j, *args, v)
        return R(t, v)
    return expand.copy('scalar_thresholds', edit)


def prove():
    x, u, c, e, r, D0, f = vs = vv(1630, 7)
    n = row(x)
    hs = move_rules(*vs)
    pr = list(map(hyp, hs))
    laws = split(law(previous('path_vertex'), x, u, *pr[:4]), 9)
    j = V(1701)
    y, z, v, a, t, h, b = vv(1638, 7)
    lim = suc(mul(c, D0))
    idx = [(y, u), (z, u), (v, suc(c)), (a, lim)]
    ly, lz, lv, la = [p for val, p in slots0(idx)]

    def at_path(i):
        L = path_length(x, i)
        point = (j, suc(L))
        tests = inst(pr[16 + i], j, hyp(LT(*point)))
        data = law(threshold_source(x, u, c, i, j), *frame(), n, u, c, D0, f, *pr[8:16], proj(pr[0], 0), tests)
        full, step, top, _, leaf = split(data, 5)
        first, unique = split(laws[i])
        value = hyp(entry(W.Z, z, v))
        move = hyp(path_vertex(x, u, i, j, y, z))
        query = moved_test(x, u, c, i, j, y, t)

        def enter(lh, point0):
            edge, reading = split(point0)
            same = law(unique, j, y, ly, h, lh, z, lz, edge, move)

            def unpack0(lb, raw):
                node, less = split(raw)
                actual = rw(same, lambda Y: entry(W.Z, Y, b), node)
                eq0 = law(pr[5], W.Z, at(D.zgt, n), z, lz, b, lb, v, lv, actual, value)
                return H(eq0, less)
            return get(reading, b, unpack0)
        forward = get(hyp(query), h, enter)
        small = Bex(V(1621), suc(c), AND(entry(W.Z, z, V(1621)), LT(t, V(1621))))
        back = give(query, z, lz, pair(move, give(small, v, lv, pair(value, hyp(LT(t, v))))))
        match = intro_all([(t, c)], equiv(query, LT(t, v), forward, back))
        cut = V(1460)
        compare = intro_all([(cut, c)], inst(match, cut, hyp(LT(cut, c))))
        cell0 = hyp(rail_value(c, D0, num(i), j, W.Z, y, a))
        exact = law(leaf, y, ly, v, lv, compare, a, la, cell0)
        value0 = trans(exact, pa(12, v, D0))
        out = intro_all(idx, intros([move.f, value.f, cell0.f], value0))
        return pair(first, intro_all([point], pack(full, step, top, out)))
    return gens([*frame(), *vs], intros(hs, pack(*map(at_path, range(8)))))


if __name__ == '__main__':
    run(prove)
