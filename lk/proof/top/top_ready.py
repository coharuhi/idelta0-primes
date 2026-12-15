"""One arithmetic certificate exposes an aligned tree for an arbitrary bounded test."""
from top_offer import *


def prove(selected0, installed, decode):
    setup_arrays()
    fields, idx = data_fields()
    h, b, m, J, Q = fields
    u, code = V(852), V(977)
    q = radix(up(h))
    s = rep(q, 6)
    M = mul(floor_size(q), Q)
    common = hyp(design(code))
    xs = design_names()
    fit = hyp(LE(u, M))

    def take(g):
        guards, e = split(g)
        distinguish(-W.expr[selected0.f][1], installed.f)
        ready = law(selected0, installed, h, b, Q, *xs, guards, u, fit)
        apply0 = law(decode, h, b, Q, *xs, code, u, s, twice(W.O), e)
        distinguish(-W.expr[apply0.f][1], ready.f)
        out = use(apply0, ready)
        return gen(u, intro(fit.f, out))
    return gens([h, b, Q, code], intro(common.f, descend(common, xs, take)))


if __name__ == '__main__':
    certify(prove)
