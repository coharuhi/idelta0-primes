"""One predictor on points for all rows, with all weights and score conditions paid."""
from selected import *
import genuine_score as D0, offdiag as O, genuine as G


def translate(a, b):
    try:
        key, xs = parts(a)
    except (ValueError, AssertionError, IndexError):
        return R(a, b)
    if key == 31:
        return D0.mass(*xs, b)
    if key == 33:
        return D0.label(*xs, b)
    if key == 34:
        assert b == W.Z
        return D0.predicted(*xs)
    return R(a, b)


def build():
    O.symbols()
    D0.n, D0.q, D0.B = G.n, G.q, G.Pass.B
    ren = dict(zip([460, 461, 462, 463, 840, 841], range(4081, 4087)))
    source = expand.copy('linked', translate, lambda j: ren.get(j, j))
    hs, pr = guards_of(at(source, *G.params))
    assert len(hs) == 21
    paid = apply(at(reuse.copy('genuine_score'), *G.params), *map(hyp, [*hs[:9], *hs[10:14]]))
    for j, f in zip([16, 17, 18, 20], split(paid, 4)):
        assert hs[j] == f.f, (j, show(hs[j], 7), show(f.f, 7))
        pr = cut(f, pr)
    return gens(G.params, intros([*hs[:16], hs[19]], pr))


if __name__ == '__main__':
    C.init0(sys.argv[1], 5)
    W.finish(build())
