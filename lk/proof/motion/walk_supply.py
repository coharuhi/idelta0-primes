"""Supply all the non-scalar clauses of the variance proof, including the zero mixed root."""
from realize_data import *
from locations import branch


def affine_laws(n, u, C, e, T, proof):
    full, one, step, top = split(proof, 4)
    k, y, l, r, a, b, d = vv(3302, 7)
    h = V(1582)
    cap = suc(C)
    pos = [(k, suc(n)), (y, u)]

    def read(la, g):
        return give(Bex(a, cap, T(k, y, a)), a, la, g)
    ready = intro_all(pos, get(many(full, *slots0(pos)), a, read))
    idx = [(k, n), (y, u), (l, u), (r, u), *ran([a, b, d], cap)]
    terms = [branch(n, u, mask_at, k, y, l, r), T(suc(k), y, a), T(k, l, b), T(k, r, d)]
    moved, parent, left0, right0 = map(hyp, terms)
    eq0, edge0 = split(moved)

    def take(lh, data):
        left = rw(eq0, lambda z: T(k, z, b), left0)
        pairs = slots0(idx)
        ref = many(step, pairs[0], (h, lh), pairs[1], *pairs[3:])
        return apply(ref, *split(data), parent, left, right0)
    local = intro_all(idx, intros(terms, get(edge0, h, take)))
    return ready, local


def prepare(q, x, u, c, e, r, t, D0, f, outer, eps):
    matrices, before, after, roots = conditioned(q, x, u, c, e, r, t, D0, f, outer, eps)
    lr, lt, old, new = map(hyp, roots)
    n = row(x)
    grids, entries = split(law(previous('signed_matrices'), *frame(), x, u, c, e, r, D0, f, outer, *map(hyp, matrices)))
    data0 = law(path_proof(False), *frame(), q, x, u, c, e, r, D0, f, *map(hyp, before), lr)
    data1 = law(path_proof(True), *frame(), q, x, u, c, e, t, D0, f, *map(hyp, after), lt)
    price, paths, laws0, square0, ends = split(data0, 5)
    _, _, laws1, square1, _ = split(data1, 5)

    def substitute(t0, v):
        tag, args = locate(t0)
        if tag == 23 and len(args) == 2:
            return other_entry(*args, v)
        return R(t0, v)
    values = expand.copy('zero_product', substitute)
    first, second, roots0, cross = split(law(values, n, u, c, e, r, t, D0, *map(hyp, after[6:10]), last_le(lr), last_le(lt)), 4)
    cap, fee = cross_bounds(c, e, D0)
    cost0 = affine_laws(n, u, cap, fee, changed(c, D0, r, t, 0), first)
    cost1 = affine_laws(n, u, cap, fee, changed(c, D0, r, t, 1), second)
    pos = proj(hyp(matrices[0]), 0)
    a, b = vv(1484, 2)
    idx = ran([a, b], suc(cap))
    target = intro_all(idx, many(roots0, (W.Z, pos), (W.Z, pos), *slots0(idx)))
    givens = [*map(hyp, matrices[:8]), *[t for gr in matrices[9:13] for t in split(hyp(gr), 13)],
        *[t for z in split(grids, 4) for t in split(z)],
        *[t for z in split(paths, 8) for t in split(z)], *split(laws0, 4), *split(laws1, 4), *cost0, *cost1, target]
    return price, givens, pack(entries, square0, square1, ends, cross)


def prove():
    vs = parameters0()
    hs = received(*vs)
    theory = walk_at(hyp(statement('walk_instance')), *vs)
    required, _ = premise_list(theory)
    print('inputs', len(hs), 'walk requirements', len(required), flush=True)
    price, actual, leaves = prepare(*vs)
    facts = {p.f: p for p in actual}
    needed = required[:-2] + required[-1:]
    for i, formula in enumerate(needed):
        if formula not in facts:
            print('not found', i, show(formula, 7), flush=True)
    rows = pack(*(facts[g] for g in needed))
    return gens([*frame(), *vs], intros(hs, pack(price, rows, leaves)))


if __name__ == '__main__':
    run(prove)
