"""Reindex the four signed lists, including both diagonal columns and the four exceptional slots."""
from wire_terms import *


def array_frames(x, c):
    return [*guards(x, c), guards(x, cell(c))[6], guards(row(x), c)[7], guards(length(x, 0), c)[7]]


def list_data(x, u, c):
    return [conj(*list_rules(length(x, g), u, c, matrix_term(x, u, g))) for g in range(4)]


def prove():
    x, u, c = vs = vv(1112, 3)
    y, *neighbors = points = vv(2613, 5)
    n = row(x)
    hs = [*array_frames(x, c), *list_data(x, u, c)]
    *fr, lp0, lp1, lp2, lp3 = map(hyp, hs)
    lists = [lp0, lp1, lp2, lp3]
    originals = split(lp3)
    pos = ran(points, u)
    limits = [l for _, l in slots0(pos)]
    ly = limits[0]
    moves = motion_places(x, u, points)
    gates = list(map(hyp, moves))
    i, v, w = V(3402), V(3404), V(3405)
    a, b = vv(1115, 2)
    li = hyp(LT(i, x))
    raw = previous('raw_columns')
    local = {z: split(law(raw, n, u, c, z, *originals, lz), 4) for z, lz in zip(points, limits)}
    shifted = previous('wire_terms')

    def item(g):
        K = length(x, g)
        X = matrix_term(x, u, g)
        base = split(law(list_columns(X), K, u, c, y, *split(lists[g]), ly), 4)
        ids = lanes(g)
        m = len(ids)

        def one_lane(l):
            z = vertex(g, l, points)
            lz = limits[points.index(z)]
            j = slot_of(g, i, l)
            d = destination(g, l)
            k = index(i, d)
            lk = small_pos(x, i, li, d)
            exists = many(originals[0], (k, lk), (z, lz))
            if g == 0:
                law0 = split(law(shifted, x, u, i, y, z, a, b, li, lz), 4)[l]
                lj, ready = split(law0)
                hit = use(ready, gates[l])
            else:
                lj = li if g != 3 else lk
                cond = X(j, y, a, b)
                hit = intro(cond, hyp(cond))
            return z, j, lj, k, lk, exists, hit
        lanes0 = {l: one_lane(l) for l in ids}

        def each(col):
            bound = col_bound(c, col)
            cap = suc(bound)
            A = col_graph(c, X, y, col)
            first, alone, point = split(base[col], 3)
            fields = []
            comparisons = []

            def lane(l):
                z, j, lj, k, lk, exists, hit = lanes0[l]
                B = restrict(raw_graph(u, c, z, col), destination(g, l))
                present, unique, read = split(local[z][col], 3)
                for f in (present, unique):
                    fields.append(intro_all([(i, x)], inst(f, k, lk)))
                terms = [A(j, v), B(i, w)]

                def take(la, lb, g0):
                    pair0 = use(hit, g0)
                    val = col_term(col, a, b)
                    low0, p0 = split(law(point, j, lj, a, la, b, lb, pair0))
                    low1, p1 = split(law(read, k, lk, a, la, b, lb, g0))
                    eq0 = law(alone, j, lj, v, hyp(LT(v, cap)), val, low0, hyp(terms[0]), p0)
                    eq1 = law(unique, k, lk, val, low1, w, hyp(LT(w, cap)), p1, hyp(terms[1]))
                    return trans(eq0, eq1)
                same = wrap_ex(exists, [a, b], take)
                comparisons.append(intro_all([(i, x), (v, cap), (w, cap)], intros(terms, same)))
                return B
            funcs = [A, *map(lane, ids)]

            def plug(t, v):
                tag, args = locate(t)
                if tag in range(54, 55 + m) and len(args) == 1:
                    return funcs[tag - 54](*args, v)
                return R(t, v)
            template = {1: 'same_column', 2: 'two_lanes', 4: 'four_lanes'}[m]
            prog = at(expand.copy(template, plug), *frame(), x, bound)
            sizes = [*fr[:6], fr[6 if col < 2 else 8], fr[7]]
            if m > 1:
                sizes.append(fr[9 if m == 2 else 10])
            for val in [*sizes, first, alone, *fields, *comparisons]:
                distinguish(-W.expr[prog.f][1], val.f)
                prog = use(prog, val)
            eq0 = split(prog, 2 * m + 3)[-1]
            return pair(point, eq0)
        out = pack(*map(each, range(4)))
        print('list', g, W.total_lines, flush=True)
        return out
    data = pack(*map(item, range(4)))
    end = intro_all(pos, intros(moves, data))
    return gens([*frame(), *vs], intros(hs, end))


if __name__ == '__main__':
    run(prove)
