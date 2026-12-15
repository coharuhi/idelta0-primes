"""Reorder the local tree laws and turn genuine leaf predicates into both exact grid clauses."""
from matrix_data import *
from locations import branch


def grid_indicator(side, k, y, i, j, t, v):
    return tagged(51 + side, [k, y, i, j, t], v)


def grid_source(n, u, K, c, D0, f, X=signed0, loc=mask_at, T=grid_indicator):
    i, j, t = V(856), V(857), V(3402)

    def side0(side):
        def leaf(y):
            return product_test(c, X, side, i, j, y, t)

        def node(k, y, v):
            return T(side, k, y, i, j, t, v)
        return every([(i, K), (j, K), (t, cell(c))], [], smalltree(n, u, D0, f, loc, node, leaf))
    return [side0(side) for side in range(2)]


def array_to_grid(n, u, Q, D0, f, rows, T, loc, match):
    k, y, l, r, a, b, d, v, s = vv(3302, 9)
    j, x, v0, w0 = vv(3402, 4)
    h, p, g = vv(3460, 3)
    cap = suc(D0)
    lj, ly = hyp(LT(j, Q)), hyp(LT(y, u))
    full, one, step, same, leaf = split(inst(rows, j, lj), 5)
    point = [(k, suc(n)), (y, u)]

    def at0(lx, record):
        return give(Bex(x, cap, T(k, y, j, x)), x, lx, record)
    available = intro_all([*point, (j, Q)], get(many(full, *slots0(point)), x, at0))
    vs = ran([v0, w0], cap)
    single0 = intro_all([*point, (j, Q), *vs], many(one, *slots0([*point, *vs])))
    pos = [(k, n), (y, u), (l, u), (r, u)]
    values = ran([h, p, g], cap)
    source = branch(n, u, loc, k, y, l, r)
    edge0, other = split(hyp(source))
    lits = [T(suc(k), y, j, h), T(k, l, j, p), T(k, r, j, g)]

    def enter(ld, record):
        left = rw(edge0, lambda z: T(k, z, j, p), hyp(lits[1]))
        call = many(step, (k, hyp(LT(k, n))), (d, ld), (y, ly), (r, hyp(LT(r, u))), *slots0(values))
        return apply(call, *split(record), hyp(lits[0]), left, hyp(lits[2]))
    local = intro_all(pos, intro(source, intro_all([(j, Q), *values], intros(lits, get(other, d, enter)))))
    upper = [(y, u), *ran([a, b], cap)]
    root = intro_all([(j, Q), *upper], many(same, *slots0(upper)))
    guard, equivalence = match(y, ly, s, j)
    val = T(W.Z, y, j, x)
    proof = law(leaf, y, ly, x, hyp(LT(x, cap)), hyp(val))
    result = transfer_indicator(proof, equivalence)
    at_leaf = intro_all([(y, u), (s, suc(Q))], intro(guard, intro_all([(j, Q), (x, cap)], intro(val, result))))
    return pack(available, single0, local, root, at_leaf)


def prove():
    n, u, K, c, D0, f = vs = vv(1024, 6)
    i, j = V(856), V(857)
    ids = [(i, K), (j, K)]
    hs = [list_rules(K, u, c, signed0)[1], *grid_source(n, u, K, c, D0, f)]
    single0, *source = map(hyp, hs)
    compare = previous('product_cuts')
    li, lj = map(lambda pair: hyp(LT(*pair)), ids)

    def make(side):
        selected = many(source[side], *slots0(ids))

        def T(k, y, t, v):
            return grid_indicator(side, k, y, i, j, t, v)

        def compare0(y, ly, s, t):
            target = product_record(c, signed0, side, i, j, y, s)
            comp = law(compare, K, u, c, i, j, y, s, t, single0, li, lj, ly)
            return target, use(proj(comp, side), hyp(target))
        return intro_all(ids, array_to_grid(n, u, cell(c), D0, f, selected, T, mask_at, compare0))
    return gens(vs, intros(hs, pair(make(0), make(1))))


if __name__ == '__main__':
    run(prove)
