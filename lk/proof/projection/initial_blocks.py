"""Compare the first word mean with the actual width-u node inside the larger image."""
from edge_data import *


def prove():
    N, A0, n, u, q, w, s, f, c = vs = variables0()

    def mark(y):
        return prior_image(add(mul(u, c), y))
    T = slot_graph(u, c, parent)

    def edit(t, v):
        tag, args = locate(t)
        if tag == 179:
            return prior_image(*args)
        if tag == 180:
            return parent(*args, v)
        return R(t, v)
    hs = [*clock_terms(N, A0, n, u, number), *guards(w, W.O), dy(q), LT(c, q)]
    terms = list(map(hyp, hs))
    clock = terms[:6]
    fr = terms[6:14]
    dq, lc = terms[-2:]
    du = proj(clock[-1], 0)
    old = law(expand.copy('restriction', edit), q, u, s, f, dq, du)
    tree = hyp(-W.expr[old.f][1])
    local, back = split(law(old, tree, c, lc))
    have, _, step, leaf = split(local, 4)
    data = list(map(hyp, mean_data(A0, n, u, w, s, f, entry, padded, lambda i, y: mark(y))))
    record = with_tree(n, u, w, s, entry, padded, mark, True, fr, data)
    pair0 = lift_mean(A0, n, u, w, s, f, entry, data)
    C = mul(w, s)
    y, z, x = V(1501), *vv(1510, 2)
    idx = [(y, u), (z, suc(s)), (x, suc(C))]
    ly, lz, lx = [p for _, p in slots0(idx)]
    a, b = hyp(T(W.O, y, z)), hyp(entry(W.Z, y, x))
    term = law(leaf, y, ly, z, lz, a)
    other = law(record, y, ly, x, lx, b)

    def choose(flag):
        i = int(flag.f != mark(y))
        eq0 = lift(use(proj(term, i), flag), lambda t: mul(w, t))
        eq1 = lift(use(proj(other, i), flag), lambda t: mul(W.O, t))
        return combine(eq0, setup_normal()[0](D.data(eq0)[1], D.data(eq1)[1]), flip(eq1))
    same = intro_all(idx, intros([a.f, b.f], by_cases(mark(y), choose, choose)))
    raw = at(plug_comparison('scaled_blocks', [T, entry]), N, A0, n, u, s, C, f, mul(w, f), w, W.O)
    comparison = use_arguments(raw, [*clock, have, step, *pair0, same])
    pre = hyp(parent(u, c, z))
    root = use(proj(inst(back, z, lz), 1), pre)
    origin = hyp(entry(n, W.Z, x))
    both = law(comparison, z, lz, x, lx, root, origin)
    out = rw(Y.one_l(x), lambda t: deviation(mul(w, z), t, scaled_error(n, f, mul(w, f), w, W.O)), both)
    result = intro_all(idx[1:], intros([pre.f, origin.f], out))
    return gens([*frame(), *vs], intros([*hs, tree.f, *[p.f for p in data]], result))


if __name__ == '__main__':
    run(prove)
