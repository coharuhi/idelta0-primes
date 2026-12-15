"""Identify all sixteen column sums with the old centered witnesses, in walk order."""
from reindex_lists import *


def observations(x, u, c, points, v, loc=mask_at, T=entry, frm=None):
    f = lambda y: components(u, y, loc, T)
    raw = readings(x, c, f(points[0]), base_vars(v), frm)

    def moved(l):
        z = vertex(0, l, points)
        d = destination(0, l)

        def term(col):
            F = restrict(raw_graph(u, c, z, col, loc, T), d)
            value = v[8 + 2 * l + (col % 2) + 8 * (col // 2)]
            return scan(x, col_bound(c, col), F, x, value, frm=frm)
        return conj(*map(term, range(4)))
    return [conj(*raw), *map(moved, range(4))]


def scalar(g, col, v):
    b = col % 2
    if g == 0:
        return total(v[8 + 8 * (col // 2) + b:16 + 8 * (col // 2):2])
    if g != 3:
        return v[2 * (g - 1) + 4 * (col // 2) + b]
    if col < 2:
        return grouped(base_vars(v), b)
    boundary = total(square_terms(b, *v[j:j + 2]) for j in range(24, 32, 2))
    return add(add(v[4 + b], v[6 + b]), boundary)


def scalar_assertion(x, u, c, y, v, g, col, X, frm=None):
    t = V(1130)
    K = length(x, g)
    B = suc(mul(K, col_bound(c, col)))
    return every([(t, B)], [col_sum(K, c, X, y, col, t, frm)], EQ(t, scalar(g, col, v)))


def with_values(x, u, c, points, v, loc=mask_at, T=entry, frm=None):
    return [*motion_places(x, u, points, loc), *observations(x, u, c, points, v, loc, T, frm)]


def prove(reindex):
    setup_arrays()
    x, u, c = vs = vv(1112, 3)
    y, *neighbors = points = vv(2613, 5)
    v = aux_vars()
    pos = ran(points, u)
    sizes0 = moved_sizes(x, c, v)
    hs = [*array_frames(x, c), *list_data(x, u, c)]
    motion = motion_places(x, u, points)
    inputs = observations(x, u, c, points, v)
    base, *shifted = map(hyp, inputs)
    direct = split(base, 12)
    slides = [split(g, 4) for g in shifted]
    values = slots0(sizes0)
    theorem = law(reindex, *frame(), *vs, *map(hyp, hs))
    ready = split(apply(many(theorem, *slots0(pos)), *map(hyp, motion)), 4)
    t = V(1130)

    def item(g):
        cols = split(ready[g], 4)
        K = length(x, g)
        X = matrix_term(x, u, g)

        def each(col):
            send, transfer = split(cols[col])
            cap = suc(mul(K, col_bound(c, col)))
            lt = hyp(LT(t, cap))
            read = col_sum(K, c, X, y, col, t)
            idx = [(t, lt)]
            data = [hyp(read)]
            for l in lanes(g):
                if g == 0:
                    k = 8 + 2 * l + col % 2 + 8 * (col // 2)
                    value = slides[l][col]
                else:
                    k = 2 * l + col % 2 + 4 * (col // 2)
                    value = direct[k]
                idx.append(values[k])
                data.append(value)
            if g == 3:
                for j in range(4):
                    k = 24 + 2 * j
                    sample = apply(many(send, (num(j), small_head(x, j)), *values[k:k + 2]), direct[8 + j])
                    low, val = split(sample)
                    idx.append((col_term(col, *v[k:k + 2]), low))
                    data.append(val)
            equation = apply(many(transfer, *idx), *data)
            left, right = D.data(equation)
            target = scalar(g, col, v)
            if right != target:
                equation = trans(equation, eq(right, target))
            out = intro_all([(t, cap)], intro(read, equation))
            distinguish(out.f, scalar_assertion(x, u, c, y, v, g, col, X))
            return out
        return pack(*map(each, range(4)))
    out = pack(*map(item, range(4)))
    return gens([*frame(), *vs], intros(hs, intro_all([*pos, *sizes0], intros([*motion, *inputs], out))))


if __name__ == '__main__':
    certify(prove)
