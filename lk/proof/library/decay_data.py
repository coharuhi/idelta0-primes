"""Access the exact arithmetic graphs under both existential tuples of the section theorem."""
from all_variances import *
from clock_decay import unit_power, initial, schedule, scaled, at_each, rate, contraction, weighted
from tight_energy import leaf_ceiling, top_ceiling, small_variance
from raised import grow_dy, grow_product, growth_le


class Walk(Site):
    def __init__(self, fs):
        super().__init__(fs)
        stage = law(hyp(statement('section_bound')), *self.fields, *map(hyp, actual_hs(*self.fields)))
        f = stage.f
        for v in self.idx:
            _, slot, g = W.expr[f]
            f = parts(W.sub(g, slot, v), 2)[1]
        q = self.q
        self.Q = rep(q, 5)
        self.end = rep(q, 13)
        self.size = mul(self.L, self.D)
        self.M = top_ceiling(self.n, self.D, self.c, self.L)
        self.E = cost(self)
        self.raw = split(hyp(f), 8)
        tail = split(at(self.raw[-1], *self.params), 3)[-1]
        selected, frame0, averages, final = split(code_body(tail, fs[15:]), 4)
        distinguish(selected.f, self.selected.f)
        self.space = hyp(frame0.f)
        self.averages = hyp(averages.f)
        variance0, paid = split(code_body(final, bank_vars()))
        self.variance = hyp(variance0.f)
        self.paid = hyp(paid.f)
        self.ledger = self.bank(read_all(self))
        self.vs = [*fs, *bank_vars()]

    def V(self, p, s, k, y, v):
        return variance(self, self.ledger, p, s, k, y, v)

    def score(self, d, s, v):
        return self.V(rep(d, 2), s, self.n, W.Z, v)

    def column(self, d, x, y):
        return [self.score(d, s, t) for s, t in enumerate([x, y])]

    def hs(self):
        return [*self.site_hs(), self.averages.f, self.variance.f, self.paid.f]

    def positive(self):
        given, layout, depth = stage_data(self)
        return proj(given[9], 0)

    def clock(self):
        return grow_dy(Y.products(), stage_data(self)[0][9], 5)


def low_period(site):
    p = site.positive()
    return le_le(use(pa(7, site.q), p), grow_le(p, 15))


def specialize(proof, values, facts):
    result = at(proof, *values)
    for p in facts:
        distinguish(-W.expr[result.f][1], p.f)
        result = use(result, p)
    return result
