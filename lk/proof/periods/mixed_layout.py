"""Discharge the layout assumptions from the short frame and the S175 placement certificate."""
from source175 import *


def prove():
    h, b, u, r, *lower = vv(815, 11)
    n = V(826)
    params = [h, b, u, r, *lower, n]
    hs = mixed_guards(params[:4], lower, n)
    facts = list(map(hyp, hs[:4]))
    raise_frame = previous('square')
    for _ in range(20):
        facts = split(law(raise_frame, h, b, u, r, *facts), 4)
        b, u, r = mul(b, b), mul(u, u), add(mul(b, r), r)
    source = at(proj(at(previous('slotlaws'), h, b, u, r), 1), *lower, n)
    for h0 in [*facts, *map(hyp, hs[4:])]:
        distinguish(-W.expr[source.f][1], h0.f)
        source = use(source, h0)
    distinguish(source.f, conj(*layout(lower[2], n, placement(params[:4], lower))))
    return gens(params, intros(hs, source))


if __name__ == '__main__':
    run(prove)
