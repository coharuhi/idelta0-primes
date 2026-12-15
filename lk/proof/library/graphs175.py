"""Access the explicit bounded formula of the period theorem under fresh parameter names."""
from all_periods import *


def parameters(p):
    seq = []
    f = p.f
    while f > 0 and W.expr[f][0] == 'E':
        x, f = W.expr[f][1:]
        seq.append(x)
    return seq


def fresh_codes(p):
    return vv(3920, len(parameters(p)))


def open_codes(p, fn, codes=None):
    if codes is None:
        codes = fresh_codes(p)

    def enter(pr, i):
        if i == len(codes):
            return fn(pr)
        x = codes[i]

        def inside(data):
            out = enter(data, i + 1)
            return choose(E(x, out.f), x, out)
        return unpack(pr, x, inside)
    return enter(p, 0)


def get_graph(source, n, M, w):
    period, i = V(978), V(2390)
    item = law(source, period, hyp(LT(period, suc(w))), i, hyp(LT(i, w)))
    template = tree_graph(item, n, M)

    @cache
    def tree(P, j, k, y, a):
        return W.sub(W.sub(template(k, y, a), period, P), i, j)
    return tree


def current():
    fields, idx, params, options = coordinates()
    gs = site_assumptions(fields, idx)
    old = law(hyp(statement('all_periods')), *fields, *idx, *params, *map(hyp, gs))
    return fields, idx, params, options, old
