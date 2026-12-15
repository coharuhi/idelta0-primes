"""Install the actual forest sum for independent words in the seven-tree comparison."""
from terminal_data import *


def prove():
    vs, hs, clock, forest, mean, leaf = transform(True)
    N, A0, n, u, w, s, f, c = vs
    D0, M, h, p, r = more = vv(1150, 5)
    K = mul(w, w)
    a, C, g, e = mul(K, s), mul(w, s), mul(K, f), mul(w, f)
    T = forest_sum(w, s, field(True))
    loc = setting(A0)
    graphs = [variance_graph(i, side) for i in range(2) for side in range(2)]
    cube = [T, entry, second, *graphs]
    raw = at(plug_comparison('product_blocks', cube), N, A0, n, u, a, C, M, g, e, h, s, D0, p, r)
    variance = [rule for F in graphs for rule in basic(F, n, u, M, h, loc)]
    roots = [entry(n, W.Z, p), second(n, W.Z, r)]
    flags = [LE(p, C), LE(r, C), *roots]
    clauses = [square_clause(n, u, C, M, D0, p, entry, graphs[:2]), square_clause(n, u, C, M, D0, r, second, graphs[2:])]
    y = V(1501)
    z, x, b, j, k, l, m = values = vv(1510, 7)
    idx = [(y, u), (z, suc(a)), *ran([x, b], suc(C)), *ran([j, k, l, m], suc(M))]
    readings = [T(W.O, y, z), *[F(W.Z, y, v) for F, v in zip(cube[1:], values[1:])]]
    data = list(map(hyp, readings))
    slots = slots0(idx)
    prod = apply(many(leaf, *slots[:4]), *data[:3])
    proof = [prod]
    for i in range(2):
        law0 = apply(many(hyp(clauses[i]), slots[0], slots[2 + i]), hyp(roots[i]), data[1 + i])
        for side, cmp in enumerate(split(law0)):
            j0 = 2 * i + side
            proof.append(use(inst(cmp, *slots[4 + j0]), data[3 + j0]))
    ready = intro_all(idx, intros(readings, pack(*proof)))
    result = use_arguments(raw, [*clock, *forest, *mean, *map(hyp, variance), *map(hyp, flags[:2]), ready])
    return gens([*frame(), *vs, *more], intros([*hs, *variance, *flags, *clauses], result))


if __name__ == '__main__':
    run(prove)
