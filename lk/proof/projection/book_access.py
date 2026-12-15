"""Read only the two periods needed from the single section statement S554."""
from book_site import *
from trees175 import distinguish


def under_choices(p, idx):
    f = p.f
    for v in idx:
        _, slot, g = W.expr[f]
        f = parts(W.sub(g, slot, v), 2)[1]
    return hyp(f)


def inputs(proof):
    f = proof.f
    all0 = []
    while f > 0 and W.expr[f][0] == '|':
        _, a, f = W.expr[f]
        all0.append(-a)
    return all0


def facts_for(proof, data):
    # This lookup only orders supplied derivations. Each item must be an identical formula.
    available = {p.f: p for p in data}
    flags = inputs(proof)
    for i, f in enumerate(flags):
        if f not in available:
            print('absent', i, show(f, 4), flush=True)
    return apply(proof, *(available[f] for f in flags))


class Actual(Reading):
    def __init__(self, *args):
        super().__init__(*args)
        premise = law(hyp(statement('drift_closed')), *self.fields, *map(hyp, actual_hs(*self.fields)))
        self.body = under_choices(premise, self.idx)
        info = split(self.body, 8)
        ends, _, choice = split(at(info[-1], *self.params), 3)
        distinguish(ends.f, self.ends.f)
        known = code_body(choice, self.fs[15:])
        chosen, space, means, drift, rest = split(known, 5)
        distinguish(chosen.f, self.selected.f)
        variances, _, terminal = split(code_body(rest, self.bank_names), 3)
        self.space, self.means, self.drift, self.variances0, self.terminal0 = map(lambda p: hyp(p.f),
                                              (space, means, drift, variances, terminal))
        self.eta = actual_price(self)
        self.B = Bill(self.q, self.n, self.w)
        self.guards = list(map(hyp, self.site_hs()))
        self.given, self.layout, self.depth = stage_data(self)
        self.pq = proj(self.given[9], 0)
        self.pw = lt_le(self.pq, grow_le(self.pq, 15))
        self.initial_period = under(use(pa(7, self.w), self.pw))
        self.final_period = at(D.gt, self.w)

    def common(self):
        return [*self.site_hs(), self.space.f, self.ends.f, self.means.f]

    def index_data(self):
        cover, room, *clock = split(self.guards[-1], 6)
        return [*clock, room, self.guards[-5]]

    def frame_data(self):
        short = split(self.space, 12)
        return [*short, self.given[12], self.pw]

    def word_tree(self, last):
        point = (self.w, self.final_period) if last else (W.O, self.initial_period)
        return split(inst(self.means, *point), 6)

    def endpoints(self, last):
        y, i = vv(2630, 2)
        idx = [(y, self.u), (i, self.w)]
        item = many(hyp(self.ends.f), *slots0(idx))
        return intro_all(idx, proj(item, int(last)))

    def payload(self, last):
        return [*self.word_tree(last), self.endpoints(last)]

    def prefix(self):
        return [*self.frame, self.N, self.A, self.n, self.u]

    def total_variance(self):
        return split(inst(self.variances0, self.w, self.final_period), 4)


def actuals():
    return [Actual(*args) for args in twin_args()]


def first_sample():
    return Actual(*twin_args()[0])
