"""One step with actual tree entries, thresholds and label neighbors as the only local input."""
from walk_instance import *


def parameters0():
    return vv(1550, 11)


def margin(x, c):
    return add(add(twice(c), mul(x, c)), add(mul(x, cell(c)), c))


def sum_cap(q, c, D0):
    return mul(cut_limit(q, c), D0)


def sum_error(q, c, f):
    return mul(cut_limit(q, c), f)


def walk_at(src, q, x, u, c, e, r, t, D0, f, outer, eps):
    foreign = vv(4020, 4)
    base = at(src, *foreign, q, c, D0, r, t, *foreign)
    base = at(gens(foreign, base), *frame())
    size = margin(x, c)
    cap, fee = cross_bounds(c, e, D0)
    value = sum_cap(q, c, D0)
    error = sum_error(q, c, f)

    def entries(mix, A):
        return [A, A, mix, *([A] * 8)]
    return at(base, x, u, outer, c, D0, f, e, r, size, mul(num(4), c), eps, twice(t), twice(r), *entries(cap, value), *entries(fee, error))


def path_proof(after):
    def edit(x, v):
        tag, args = locate(x)
        if tag == 23 and len(args) == 2 and after:
            return other_entry(*args, v)
        if tag is not None and 242 <= tag < 260 and len(args) == 4:
            i, s = divmod(tag - 242, 2)
            return path_table(after)(i, s, *args, v)
        return R(x, v)
    return expand.copy('path_roles', edit)


def conditioned(q, x, u, c, e, r, t, D0, f, outer, eps):
    h0 = shape_hs(x, u, c, e, r, D0, f, outer)
    h1 = motion_hs(q, x, u, c, e, r, D0, f, bank=path_table(False))
    h2 = motion_hs(q, x, u, c, e, t, D0, f, T=other_entry, bank=path_table(True))
    roots = [LT(r, suc(c)), LT(t, suc(c)), entry(row(x), W.Z, r), other_entry(row(x), W.Z, t)]
    return h0, h1, h2, roots


def received(q, x, u, c, e, r, t, D0, f, outer, eps):
    hs = conditioned(q, x, u, c, e, r, t, D0, f, outer, eps)
    return list(dict.fromkeys(t for g in hs for t in g))


def local_data(x, u, c, r, t, eps, points, inputs, v, loc=mask_at, A=entry, B=other_entry, frm=None):
    a0, a1, *neighbors = inputs
    y = points[0]
    hs = [A(W.Z, y, a0), B(W.Z, y, a1), *[A(W.Z, z, a) for z, a in zip(points[1:], neighbors)]]
    value = EQ(mul(num(16), a1), add(mul(num(8), a0), total(neighbors)))
    approx = residual(base_vars(v), twice(a0), twice(r), eps)
    return [*hs, *edge_words(x, u, points, loc), observed(x, u, c, points, v, loc, A, frm), *approx, value]


def local_witness(x, u, c, r, t, eps, loc=mask_at, A=entry, B=other_entry, frm=None):
    points = vv(2613, 9)
    inputs = vv(1570, 10)
    v = aux_vars()
    idx = [*ran(points[1:], u), *ran(inputs, suc(c)), *moved_sizes(x, c, v)]
    conditions = local_data(x, u, c, r, t, eps, points, inputs, v, loc, A, B, frm)
    return Ball(points[0], u, nested(idx, conj(*conditions)))


def premise_list(proof):
    data = []
    while proof.f > 0 and W.expr[proof.f][0] == '|':
        item = hyp(-W.expr[proof.f][1])
        data.append(item.f)
        proof = use(proof, item)
    return data, proof
