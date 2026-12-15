"""Both components agree separately across consecutive prefixes with the same image."""
from motion_sums import *


def symmetric_flip(u, d, y, z, g):
    k = V(2450)
    lk, dk = hyp(LT(k, u)), hyp(dy(k))
    target = iff(bit(k, y), xor(bit(k, z), EQ(k, d)))
    result = boole(target, [bit(k, y), bit(k, z), EQ(k, d)], law(g, k, lk, dk))
    return intro_all([(k, u)], intro(dk.f, result))


def coherence(q, x, u, c, D0, i, full, path):
    j = V(1701)
    y, z, h, d = V(1754), V(1755), V(1744), V(1707)
    a, b, p, r = vs = vv(1750, 4)
    L = path_length(x, i)
    first, steps = split(path)
    cap = suc(mul(cut_limit(q, c), D0))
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
    tests = [path_node(q, c, D0, i, t % 2, j if t < 2 else suc(j), W.Z, y if t < 2 else z, v) for t, v in enumerate(vs)]
    values = vv(1361, 18)
    short = [lt_trans(lj, at(D.gt, L)), add_lt(lj, W.O)]

    def at_vertex(*ar):
        *ls, rec = ar

        def exact(t):
            k = t // 2
            proof = inst(steps, [j, suc(j)][k], short[k])
            leaf = split(proj(proof, t % 2), 4)[-1]
            pairs = [[(y, ly), (z, lz)][k], (h, lh), *zip(values, ls), (vs[t], hyp(LT(vs[t], cap)))]
            return apply(many(leaf, *pairs), [src, dest][k], rec, hyp(tests[t]))
        left = trans(exact(0), flip(exact(2)))
        right = trans(exact(1), flip(exact(3)))
        return combine(P.both(left, flip(right), add), pa(3, p, b))
    # a=p and b=r imply a+r = b+p.
    proof = wrap_ex(inst(full, h, lh), values, at_vertex)
    distinguish(proof.f, EQ(add(a, r), add(b, p)))
    return intro_all([*idx, *ran(vs, cap)], intros([*conditions, *tests], proof))


def prove(sums0):
    setup_arrays()
    q, x, u, c, e, r, D0, f = vs = vv(1470, 8)
    hs = motion_hs(*vs)
    legal = law(sums0, *frame(), *vs, *map(hyp, hs))
    price, full, *paths = split(legal, 11)
    j = V(1701)

    def item(i):
        match = coherence(q, x, u, c, D0, i, full, paths[i])
        step = (j, suc(path_length(x, i)))
        old = inst(proj(paths[i], 1), j, hyp(LT(*step)))
        facts = [p for both in split(old) for p in split(both, 4)[:3]]
        supply = intro_all([step], pack(*facts))
        return pair(match, supply)
    records0 = pack(*map(item, range(8)))
    return gens([*frame(), *vs], intros(hs, pair(legal, records0)))


if __name__ == '__main__':
    certify(prove)
