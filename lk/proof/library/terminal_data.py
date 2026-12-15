"""Supply the terminal word counts, the S383 forest and the cube rules on one numbering."""
from edge_data import *


def transform(pair0):
    N, A0, n, u, w, s, f, c = vs = vv(1140, 8)
    hs = [*clock_terms(N, A0, n, u, number), *forest_conditions(w, s, f)]
    terms = list(map(hyp, hs))
    clock = terms[:6]
    fr = terms[6:]
    count_frame = fr[:6] + fr[8:10]
    mean = []
    exact0 = []
    bodies = []
    for T, F, G in [(entry, padded, word), (second, news, nextword)][:1 + int(pair0)]:
        data = list(map(hyp, mean_data(A0, n, u, w, s, f, T, F, G)))
        bodies.extend(h.f for h in data)
        exact0.append(with_tree(n, u, w, s, T, F, G, False, count_frame, data))
        mean.extend(lift_mean(A0, n, u, w, s, f, T, data))
    theorem = law(previous('forest_leaves'), *frame(), u, w, s, f, c, *fr, exact0[0])
    selected = proj(theorem, int(pair0))
    if pair0:
        selected = use(selected, exact0[1])
    forest = hyp(-W.expr[selected.f][1])
    have, step, leaves = split(use(selected, forest), 3)
    return vs, [*hs, *bodies, forest.f], clock, [have, step], mean, leaves


def variance_graph(i, side):
    return lambda k, y, v: tagged(321 + 2 * i + side, [k, y], v)


def square_clause(n, u, C, M, D0, r, T, values):
    y, a, v = V(2613), V(1491), V(1490)

    def one(j):
        return Ball(v, suc(M), IF(values[j](W.Z, y, v), EQ(v, leaf_variance(D0, a, r, j))))
    return every([(y, u), (a, suc(C))], [T(n, W.Z, r), T(W.Z, y, a)], AND(one(0), one(1)))
