"""One square comparison from product trees. Connect exact leaves, tree induction, and the two root inequalities."""
from tree_array import *
import tree_array as TA
from shifted_sign import elims


def boot(path):
    begin(path)
    global j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full, cell, comp, unit, I, J, n, u, k, y, l, r, a, b, d, e, err
    j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full = C.j, C.x, C.v, C.w, C.Z, C.O, C.fr, C.h, C.B, C.U, C.m, C.args, C.room, C.q, C.c, C.small, C.full
    comp, cell, unit, I, J = vv(800, 5)
    n, u, k, y, l, r, a, b, d = vv(3300, 9)
    e, err = V(3490), V(3820)


def graph(s):
    return lambda i, j, k, y, v: R(sums.address(46 + s, [k, y, i, j]), v)


def family(s, y, i, v):
    return R(sums.address(48 + s, [y, i]), v)


def pick(source, i, h, t, z, lt, lz):
    fields = [(x, hyp(LT(x, q))) for x in [i, h]]
    raw = split(many(source, *fields), 4)
    ab = [many(g, (t, lt), (z, lz)) for g in [raw[0], raw[2]]]

    def get0(la, g):
        return give(Bex(x, suc(cell), W.sub(g.f, a, x)), a, la, g)
    exist = get(ab[0], a, get0)
    bs = [(s, suc(cell)) for s in (v, w)]
    one = intro_all(bs, many(ab[1], *[(k, hyp(LT(k, b))) for k, b in bs]))
    return exist, one


def leaves(src, guards, pos):
    def edit(t, v):
        tag, fields = locate(t)
        if tag in (46, 47) and len(fields) == 2:
            return graph(tag - 46)(*fields, Z, y, v)
        if tag in (48, 49) and len(fields) == 1:
            return family(tag - 48, y, fields[0], v)
        return R(t, v)
    trial = at(expand.copy('squared_sum', edit), *args, comp, cell, unit)
    trial = apply(trial, *guards)
    base, rest = elims(trial, 4)
    pre = base[:]
    ly = hyp(LT(y, u))
    for side in range(2):
        data = pick(src[side], I, j, Z, y, at(D.zgt, n), ly)
        proofs = [intro_all([(I, q), (j, q)], g) for g in data]
        rest = apply(rest, *proofs)
        tests, rest = elims(rest, 1)
        pre.extend(tests)
    return [Ball(y, u, f) for f in pre], rest


def roots(src, guards, pos, rev):
    def edit(t, v):
        tag, fields = locate(t)
        if tag in (46, 47) and len(fields) == 2:
            return graph((tag - 46) ^ rev)(*fields, n, Z, v)
        return R(t, v)
    trial = at(expand.copy('offdiag_total', edit), *args, cell, err)
    out = apply(trial, *guards[:8], *guards[9:])
    inner = V(3822)
    for side in [rev, 1 - rev]:
        facts = pick(src[side], j, inner, n, Z, at(D.gt, n), pos)
        out = apply(out, *[intro_all([(j, q), (inner, q)], g) for g in facts])
    pre, final = elims(out, 1)
    return pre[0], split(final, 9)[-1]


def prove():
    guards = list(map(hyp, [*fr, LE(comp, c), LE(cell, c), LE(mul(q, cell), c)]))
    pos = hyp(LT(Z, u))
    src = [hyp(matrix_props(graph(i))) for i in [0, 1]]
    data = [sums_of(graph(i), g, *guards[-2:]) for i, g in enumerate(src)]
    pre, lemma = leaves(src, guards, pos)
    ly = hyp(LT(y, u))
    proof = lemma
    for f in pre:
        proof = cut(inst(hyp(f), y, ly), proof)
    combined = intro_all([(y, u)], proof)
    results = [roots(src, guards, pos, i) for i in [0, 1]]
    hs = [*[g.f for g in guards], pos.f, *[g.f for g in src], *pre, *[f for f, g in results]]
    total = pack(*[pr for part in data for pr in part[:2]], combined, *[g for f, g in results])
    return gens([*args, n, u, comp, cell, unit, e, err], intros(hs, total))


if __name__ == '__main__':
    boot(sys.argv[1])
    W.finish(prove())
