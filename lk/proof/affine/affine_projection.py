"""Affine labels with W words and W^2 labels. The joint count domination is internal."""
from set_projection import *
import set_projection as SP
from layers import conditions


def test(c, u, k):
    return literal(203, [c, u, k], W.Z)


def label(W0, c, x, k):
    a, b = vv(655, 2)
    u, p = V(605), V(220)
    coord = EQ(x, add(mul(W0, b), a))
    y = add(a, mul(c, b))
    rem = Bex(p, suc(y), EQ(y, add(mul(W0, p), u)))
    mark = Bex(u, W0, AND(test(c, u, k), rem))
    return Bex(a, W0, Bex(b, W0, AND(coord, AND(EQ(b, b), mark))))


def product(W0, c, j, x, k):
    a, b = vv(655, 2)
    coord = EQ(x, add(mul(W0, b), a))
    return Bex(a, W0, Bex(b, W0, AND(coord, AND(test(c, b, k), test(j, a, k)))))


def apply_labels(W0):
    def edit(t, v):
        tag, args = PN.locate(t)
        if v == W.Z:
            if tag == 200 and len(args) == 3:
                return label(W0, *args)
            if tag == 202 and len(args) == 4:
                return product(W0, *args)
        return R(t, v)
    return edit


def prove():
    for name in 'Z O N A g t k v w x y u r l a h b z T c G eq adj derive frm guard cap room limit slots M total dm pm pn prod dtot ptot K C d B H ceil q j s f i vals R0 index slim frame m J Q height0 rankhs charge'.split():
        globals()[name] = getattr(SP, name)
    W0 = V(1662)
    params = [*frm, q, M, A, g, W0, C, d, T, m, J, Q]
    P0 = square(W0)
    hs = [LE(W0, AC.high), LT(Z, W0)]
    ready = at(expand.copy('set_projection', apply_labels(W0)), *frm, q, M, A, g, P0, C, d, T, m, J, Q)
    n = len(frame) + 1 + len(rankhs) + 2 + 2 + 3 + 2 + 3
    prem = conditions(ready, n)
    print('before affine', W.proofs, flush=True)
    a0, b0, z0 = vv(1663, 3)

    def edit(t, v):
        tag, args = PN.locate(t)
        if tag in (146, 147) and len(args) == 1 and v == Z:
            return test(a0 if tag == 146 else b0, *args, z0)
        return R(t, v)
    c0, j0, w0, i0 = vv(1593, 4)
    joint = at(gens([a0, b0, z0], expand.copy('affine_hits', edit)), j0, c0, k, *frm, W0, q, j0, c0)
    large = LE(P0, AC.high)
    short = LE(q, AC.high)
    uses = apply(joint, *map(hyp, [*CT.guards, large, hs[0], short, hs[1], LT(j0, c0), LT(c0, q)]))
    size = CT.bound(P0)
    hit = many(uses, (w0, hyp(LT(w0, size))), (i0, hyp(LT(i0, size))))
    actual = intro_all([(k, M), (c0, q), (j0, c0), (w0, size), (i0, size)], hit)
    assert actual.f == prem[-4], (actual.f, prem[-4])
    supply = apply(ready, *map(hyp, prem[:-4]), actual, *map(hyp, prem[-3:]))
    return gens(params, intros([*prem[:-4], *hs, *prem[-3:]], supply))


if __name__ == '__main__':
    init_set(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
