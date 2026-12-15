"""One common code for every pair of leaf parameters of the covered source cube."""
from install175 import *
from rebase import lift_tree, scale_facts
from decode_test import interpretation


def source_tree(clause, n, u, c, e, B, F):
    # Recover the graph below its quantified variables. Check all five clauses.
    k, z, v = V(3302), V(3303), V(3306)
    _, target = body(parts(clause.f, 5)[0], [(k, suc(n)), (z, u)])
    _, G = parts(W.expr[target][2], 2)
    assert W.expr[target][1] == v

    @cache
    def graph(i, y, q):
        return W.sub(W.sub(W.sub(G, k, i), z, y), v, q)
    distinguish(initial(n, u, c, e, B, graph, F), clause.f)
    return graph


def matching(n, m, u, B, tm, tu, A=mask_at):
    def mapbit(t, v):
        tag, args = locate(t)
        if tag == 9 and len(args) == 1:
            return B(args[0], v)
        if tag == 4 and len(args) == 1:
            return A(args[0], v)
        return R(t, v)
    rename = lambda j: 921 + j - 1200 if 1200 <= j <= 1203 else 920 if j == 3 else j
    rel = expand.copy('relocate', mapbit, rename)
    return split(law(rel, n, m, u, *tm, *tu), 8)


def open_group(installed, n, m, s, pre, frame_facts, px, lx, upper, tm, cover, A=mask_at, test=question):
    hi, lo = original_frame()
    B = placement(hi, lo)
    u = lo[2]
    x = twice(V(1800))
    J = V(2413)
    c, e = precision(x, J)
    at_inputs = [n, m, *hi, *lo]
    source = at(installed, *at_inputs, *inputs175())
    for p in pre:
        distinguish(-W.expr[source.f][1], p.f)
        source = use(source, p)
    code = V(2904)
    supply = proj(source, 1)
    assert W.expr[supply.f][1] == code
    cap = W.expr[parts(W.expr[supply.f][2], 2)[0]][2]
    levels = split(law(previous('mixed_layout'), *hi, *lo, n, *frame_facts), 3)
    pos, paid = split(law(previous('precision175'), x, J, s, px, lx, upper))
    rounding = scale_facts(c, s, e, pos, paid)
    tr = matching(n, m, u, B, tm, [frame_facts[8], *levels], A)

    def take(lc, proof):
        group = proj(proof, 0)
        a, b = vv(3331, 2)
        ctx = [(a, u), (b, u)]
        point = many(group, *slots0(ctx))
        H = lambda y: test(a, b, y)
        F = lambda z: oracle(at_inputs, A, test)(a, b, z)
        G = source_tree(point, n, u, c, e, B, F)
        compat = interpretation(n, m, u, A, B, H, tr, cover)
        tree = lift_tree(n, m, u, c, s, e, A, B, G, H, F, tr, point, compat, rounding)
        tree = cut(levels[0], tree)
        all0 = intro_all(ctx, tree)
        return give(Bex(code, cap, all0.f), code, lc, all0)
    return get(supply, code, take)


def plan_args():
    return [V(2430), V(1800), *vv(1200, 5), V(3852), V(401), V(1762), V(3), *vv(2712, 4),
               V(2731), V(2413), V(2310), *vv(2182, 4)]


def layout_inputs(n, m, A=mask_at):
    return [dy(m), *layout(m, n, A), covers(n, m, A)]


def prove(installed):
    setup_arrays()
    m, s = vv(850, 2)
    n = V(2731)
    x = twice(V(1800))
    hi, lo = original_frame()
    allguards = body(at(installed, n, m, *hi, *lo, *inputs175()).f, [], 52)[0]
    frm = mixed_guards(hi, lo, n)
    size = [LE(floor175(), x), LE(V(2413), x), LE(s, upper_scale(x))]
    cube = layout_inputs(n, m)
    hs = [*allguards, *frm, *size, *cube]
    result = open_group(installed, n, m, s, list(map(hyp, allguards)), list(map(hyp, frm)), *map(hyp, size),
                      list(map(hyp, cube[:-1])), hyp(cube[-1]))
    return gens([*plan_args(), m, s], intros(hs, result))


if __name__ == '__main__':
    certify(prove)
