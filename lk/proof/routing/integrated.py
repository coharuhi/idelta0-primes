"""Apply the packed reconstruction to the full 32-layer interpolant."""

from routing import *
import routing as T


def substitute(a, b):
    try:
        key, xs = parts(a)
    except (ValueError, AssertionError, IndexError):
        return R(a, b)
    if key == 24:
        assert b == W.Z
        return grid(*xs)
    if key == 36:
        return answer(*xs, b)
    if key == 35:
        assert b == W.Z
        return R(a, W.O)
    return R(a, b)


def encoder():
    family = apply(at(reuse.copy('full'), *G.old), *map(hyp, G.conditions), PP.field0)
    actual = apply(at(family, T.width), T.xy, G.lt_d)
    assert actual.f == T.model
    return cut(refl(T.q), actual)


def build(with_full=True):
    ren = {840: 3822, 465: 3823}
    proof = expand.copy('predicted', substitute, lambda j: ren.get(j, j))
    hs, out = guards_of(at(proof, *G.params))
    assert len(hs) == 17
    print('decoder ready', flush=True)
    family = encoder() if with_full else hyp(T.model)
    real = apply(at(reuse.copy('routing'), *T.par), *map(hyp, T.hyps), family)
    assert hs[15] == real.f, (show(hs[15], 8), show(real.f, 8))
    out = cut(real, cut(PP.ps, cut(PP.side, out)))
    pre = [hs[0], T.xy.f, *hs[3:15], hs[16]]
    if not with_full:
        pre.append(T.model)
    return gens([*G.params[:5], T.width, *G.params[7:]], intros(pre, out))


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(build())
