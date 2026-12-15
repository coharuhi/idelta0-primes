"""Matrix of bounded averaging trees. The row, total, and diagonal sums use the original prefix syntax."""
from mixed_sum import *
import mixed_sum as MS
from pairednodes import locate
import inst as expand


def begin(path):
    prepare(path)
    global j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full, cell, comp, unit, I, J, n, u, k, y, l, r, a, b, d, e
    j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full = C.j, C.x, C.v, C.w, C.Z, C.O, C.fr, C.h, C.B, C.U, C.m, C.args, C.room, C.q, C.c, C.small, C.full
    comp, cell, unit, I, J = vv(800, 5)
    n, u, k, y, l, r, a, b, d = vv(3300, 9)
    e = V(3490)


def props(f, limit, err):
    M = suc(limit)
    available = Ball(k, suc(n), Ball(y, u, Bex(a, M, f(k, y, a))))
    same = every([(k, suc(n)), (y, u), (a, M), (b, M)], [f(k, y, a), f(k, y, b)], EQ(a, b))
    law = every([(k, n), (y, u), (l, u), (r, u), (a, M), (b, M), (d, M)],
              [edge(k, y, l, r), f(suc(k), y, a), f(k, l, b), f(k, r, d)], pairlaw(a, b, d, err))
    top = every([(y, u), (a, M), (b, M)], [f(n, y, a), f(n, Z, b)], EQ(a, b))
    return [available, law, same, top]


def member(f, i):
    return lambda k, y, v: f(i, k, y, v)


def summed(f, limit, idx):
    def g(k, y, v):
        with settings(limit, idx):
            return scan(lambda i, a: f(i, k, y, a), q, v)
    return g


def clamps(f, limit):
    return lambda i, k, y, v: AND(LT(v, suc(limit)), f(i, k, y, v))


def lift_family(f, limit, err, source, upper=None, idx=3406, wide=None):
    """From individual tree proofs at each i < q to their summed tree. Optionally widen the digits."""
    src = split(inst(source, j, hyp(LT(j, q))), 4)
    code = clamps(f, limit) if wide else f
    target = c if wide else limit
    M = suc(target)

    def replace(t, v):
        tag, fields = locate(t)
        if tag == 25 and len(fields) == 3:
            k0, y0, j0 = fields
            return code(j0, k0, y0, v)
        return R(t, v)

    def rename(i):
        return idx + i - 3406 if i in (3406, 3407) else i
    rule = at(expand.copy('summed_tree', replace, rename), h, B, U, m, q, target, n, u, err)
    large = hyp(fr[6])
    height = D.data(hyp(fr[-1]))[0]
    space = large if upper is None else le_lt(P.scale(height, upper), large)
    first = apply(rule, *map(hyp, fr[:6]), space, hyp(fr[7]), hyp(LT(Z, u)))

    def wrap(p, l):
        return pair(l, p) if wide else p

    def given(p, l):
        return split(p) if wide else (l, p)

    def cast(l):
        return lt_le(l, D.add_r(wide, O)) if wide else l
    node = [(k, suc(n)), (y, u)]

    def items(bs):
        return [(s, hyp(LT(s, t))) for s, t in bs]

    def available(lx, p):
        return give(Bex(x, M, code(j, k, y, x)), x, cast(lx), wrap(p, lx))
    all0 = intro_all([*node, (j, q)], get(many(src[0], *items(node)), x, available))

    def read(pr, bs, positions, vals):
        entries = [hyp(code(j, k0, y0, v0)) for (k0, y0), v0 in zip(positions, vals)]
        data = [given(t, hyp(LT(v0, M))) for t, v0 in zip(entries, vals)]
        use0 = many(pr, *items(bs), *[(s, p[0]) for s, p in zip(vals, data)])
        return [s.f for s in entries], use0, [p[1] for p in data]
    vals = [V(3404), V(3405)]
    needed, rule0, gs = read(src[2], node, [(k, y)] * 2, vals)
    same = intro_all([*node, (j, q), *bounds(vals, M)], intros(needed, apply(rule0, *gs)))
    br = [(k, n), (y, u), (l, u), (r, u)]
    vals = vv(3460, 3)
    needed, rule0, gs = read(src[1], br, [(suc(k), y), (k, l), (k, r)], vals)
    branch = hyp(edge(k, y, l, r))
    local = intro_all(br, intro(branch.f, intro_all([(j, q), *bounds(vals, M)], intros(needed, apply(rule0, branch, *gs)))))
    needed, rule0, gs = read(src[3], [(y, u)], [(n, y), (n, Z)], [a, b])
    top = intro_all([(j, q), (y, u), (a, M), (b, M)], intros(needed, apply(rule0, *gs)))
    result = apply(first, all0, same, local, top)
    tree = summed(code, target, idx)
    assert result.f == conj(*props(tree, mul(q, target), mul(q, err)))
    return result, tree


def matrix(i, j, k, y, v):
    return R(sums.address(46, [k, y, i, j]), v)


def matrix_props(matrix):
    return every([(I, q), (J, q)], [], conj(*props(lambda k, y, v: matrix(I, J, k, y, v), cell, e)))


def sums_of(matrix, src, low, high):
    li = hyp(LT(I, q))
    row, tree = lift_family(lambda j, k, y, v: matrix(I, j, k, y, v), cell, e, inst(src, I, li), low, 3810)

    def rows(i, k, y, v):
        return summed(lambda j, k, y, v: matrix(i, j, k, y, v), cell, 3810)(k, y, v)
    total, forest = lift_family(rows, mul(q, cell), mul(q, e), intro_all([(I, q)], row), wide=high)
    diag = intro_all([(I, q)], many(src, (I, li), (I, li)))
    diagonal, line = lift_family(lambda i, k, y, v: matrix(i, i, k, y, v), cell, e, diag, wide=low)
    return total, diagonal, forest, line


def prove():
    low, high, positive, source = map(hyp, [LE(cell, c), LE(mul(q, cell), c), LT(Z, u), matrix_props(matrix)])
    total, diag, _, _ = sums_of(matrix, source, low, high)
    return gens([*args, n, u, cell, e], intros([*fr, low.f, high.f, positive.f, source.f], pair(total, diag)))


if __name__ == '__main__':
    begin(sys.argv[1])
    W.finish(prove())
