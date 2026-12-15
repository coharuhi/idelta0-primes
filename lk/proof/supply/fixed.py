"""The fixed-parameter discrepancy bound for use after the designs have been chosen."""
from selected import *
import mixed as M, averaged as AV, layout as G, supply


def constants():
    h = V(1800)
    physical = vs(1200, 5)
    X = twice(h)
    p = V(1762)
    q = suc(p)
    d = V(3942)
    m, l = V(3852), V(401)
    ht, b, u, pre, c = physical
    side = W.O
    for _ in range(8):
        side = mul(X, side)
    size = mul(twice(twice(W.O)), side)
    A = M.A
    params = [A, h, *physical, m, l, p, d]
    hard = [*physical, X, size, l, m, l, ht, b, u, pre, p, X, d, G.degree(X), u, mul(M.two, A)]
    return params, hard


def build():
    params, hard = constants()
    A, h, ht, b, u, pre, c, m, l, p, d = params
    q = suc(p)
    C.m = span.up(q, 6)
    src = expand.copy('arithmetic_family', M.tests, lambda i: i + 10 if 3807 <= i <= 3809 else i)
    guards, fam = guards_of(at(src, *hard))
    assert len(guards) == 22
    pos = proj(hyp(guards[7]), 0)
    phys, facts, side = space(ht, q, [b, u, pre])
    assert guards[9:15] == side
    discrepancy = M.mixing(fam, phys, facts, pos, p, d)
    # Export the discrepancy estimate under its 22 explicit assumptions.
    # The next lemma substitutes the design and discharges them by cuts.
    return gens(params, intros(guards, discrepancy))


if __name__ == '__main__':
    M.init(sys.argv[1])
    W.finish(build())
