"""One fixed arithmetic frame for the section and its two consecutive codes."""
from test_space import *
from test_nodes import shield, peel, key_vars, contexts, test_graph
from matrix_data import matrix_term, product_test
from motion_cuts import motion_cut


def family_vars():
    # These indices occur in neither of the old source derivations.
    return [*vv(3269, 15), *vv(3223, 16), *vv(3247, 5)]


def bank_vars():
    return [*vv(3424, 7), *vv(3444, 11), *vv(3464, 3)]


def code_body(p, variables):
    assert len(parameters(p)) == len(variables)
    f = p.f
    for v in variables:
        _, slot, g = W.expr[f]
        f = W.sub(g, slot, v)
    return hyp(f)


def prepared(fields, idx, params, codes):
    proof = hyp(statement('period_section'))
    group = law(proof, *fields, *map(hyp, actual_hs(*fields)))
    f = group.f
    for v in idx:
        _, slot, g = W.expr[f]
        f = parts(W.sub(g, slot, v), 2)[1]
    information = split(hyp(f), 8)
    ends, steps, selected = split(at(information[-1], *params), 3)
    return information, ends, steps, code_body(selected, codes)


class Site:
    def __init__(self, fs):
        self.fs = fs
        self.fields, self.idx, self.params = arguments(fs)
        h, b, m, J, Q, Y, j = self.fields
        self.frame = scale(h, b, m)
        self.x = x = self.idx[-1]
        self.h = h
        self.n = row(x)
        self.u, self.w, self.loc, self.hit = image_test(self.fields, self.idx, self.params)
        self.q = q = radix(up(h))
        self.s, self.f, self.D = rep(q, 6), twice(W.O), rep(q, 7)
        self.c = mul(self.w, self.s)
        self.L = cut_limit(self.q, self.c)
        self.e = mul(self.w, self.f)
        self.eps = epsilon(self.x, self.w, self.f)
        self.K = rep(q, 16)
        self.outer = mul(power(q, 10), rep(q, 18))
        self.info, self.ends, self.steps, self.selected = prepared(self.fields, self.idx, self.params, fs[15:])
        self.words, self.moments = split(self.selected)
        self.T = period_graph(self.words, self.n, self.u, self.w)

    @cache
    def tree(self, p):
        return aggregate(self.w, self.s, lambda i, k, y, v: self.T(p, i, k, y, v), self.frame)

    @cache
    def query(self, p, a, i, j, t, y):
        g, s = divmod(a, 2)
        A = self.tree(p)
        if a < 8:
            X = matrix_term(self.x, self.u, g, self.loc, A)
            return product_test(self.c, X, s, i, j, y, t)
        return motion_cut(self.x, self.u, self.c, g - 4, s, j, y, t, self.loc, A, self.frame)

    def raw(self, p, g, i, j, t, y):
        return select(g, [self.query(p, a, i, j, t, y) for a in range(26)])

    @cache
    def question(self):
        return shield(test_keys(), self.raw)

    def site_hs(self):
        return site_assumptions(self.fields, self.idx)

    def bank(self, p):
        idx = contexts(self.q)
        bare = test_graph(p, self.n, self.u, self.q)(*[i for i, b in idx], V(2391), V(2392), V(2396))
        for x in key_vars():
            _, var, content = W.expr[bare]
            assert var == x
            bare = parts(content, 3)[2]
        return shield(key_vars(), lambda *args: bare)


def test_keys():
    return vv(4088, 6)


def select(g, items):
    options = [AND(EQ(g, role(i)), f) for i, f in enumerate(items)]
    last = options[-1]
    for f in reversed(options[:-1]):
        last = OR(f, last)
    return last
