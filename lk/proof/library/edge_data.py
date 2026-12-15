"""Express the mean rules on the same pair of children as the signed variance rules."""
from forest_leaves import *


def number(k, d):
    return tagged(299, [k], d)


def setting(A0):
    return lambda k, d: position(A0, k, d, number)


def prior_image(y):
    return tagged(318, [y], W.Z)


def parent(t, k, v):
    return tagged(319, [t, k], v)


def slot_graph(u, c, T):
    d = V(1512)
    return lambda t, k, v: Bex(d, suc(u), AND(EQ(mul(t, d), u), T(t, add(mul(d, c), k), v)))


def news(i, y):
    return tagged(320, [i, y], W.Z)


def mean_data(A0, n, u, w, s, f, T, F, G):
    return [*rules(n, u, mul(w, s), mul(w, f), W.Z, setting(A0), T)[:3], reading(u, w, s, T, F), compatibility(u, w, F, G)]


def lift_mean(A0, n, u, w, s, f, T, facts):
    loc = setting(A0)
    full, one, step = facts[:3]
    c = mul(w, s)
    k, y, l, r, a, b, d = vv(3302, 7)
    h = V(1582)
    cap = suc(c)
    pos = [(k, suc(n)), (y, u)]

    def read(la, g):
        return give(Bex(a, cap, T(k, y, a)), a, la, g)
    ready = intro_all(pos, get(many(full, *slots0(pos)), a, read))
    idx = [(k, n), (y, u), (l, u), (r, u), *ran([a, b, d], cap)]
    tests = [branch(n, u, loc, k, y, l, r), T(suc(k), y, a), T(k, l, b), T(k, r, d)]
    moved, top, left0, right0 = map(hyp, tests)
    same, edge = split(moved)

    def take(lh, data):
        left = rw(same, lambda z: T(k, z, b), left0)
        pairs = slots0(idx)
        ref = many(step, pairs[0], (h, lh), pairs[1], *pairs[3:])
        return apply(ref, *split(data), top, left, right0)
    local = intro_all(idx, intros(tests, get(edge, h, take)))
    return ready, local


def plug_comparison(name, graphs):
    # The only bare predicate in the comparison is the original mask numbering.
    def replace(t, v):
        tag, args = locate(t)
        if tag is not None and 300 <= tag < 300 + len(graphs) and len(args) == 2:
            return graphs[tag - 300](*args, v)
        return number(t, v)
    return expand.copy(name, replace)


def with_tree(n, u, w, s, T, F, G, initial, fr, data):
    def edit(t, v):
        tag, args = locate(t)
        if tag == 23:
            return T(*args, v)
        if tag == 310:
            return F(*args)
        if tag == 311 and not initial:
            return G(*args)
        if tag == 312 and initial:
            return G(*args)
        return R(t, v)
    lemma = law(expand.copy('exact_leaves', edit), *frame(), n, u, w, s, *fr, data[1], data[3])
    return use(proj(lemma, int(not initial)), data[4])


def use_arguments(p, ps):
    for i, proof in enumerate(ps):
        f = -W.expr[p.f][1]
        if f != proof.f:
            print('input', i, flush=True)
            distinguish(f, proof.f)
        p = use(p, proof)
    return p


def variables0():
    return vv(1140, 9)
