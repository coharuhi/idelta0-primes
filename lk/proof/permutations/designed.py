"""Insert the eight-digit test into every prediction, including the diagonal construction."""
from fixed import *
import product as PP


def get_layout():
    # Keep these parameters distinct even under the full proof substitution.
    layout = list(vs(149, 22))
    h, B, U, m, n, Q, J, w, cap, total, N, r, b, u, p, word, L, t, current, plant, seed, A = layout
    p0 = V(171)
    q = suc(p0)
    layout[10] = mul(span.up(q, 5), q)
    layout[-1] = M.A
    return layout, p0


def first(f):
    return -W.expr[-f][1]


def rest(f):
    return -W.expr[-f][2]


def body(f):
    return W.expr[-W.expr[-f][2]][2]


def template():
    inputs, p0 = get_layout()
    pr = supply.hold('indices')
    for item in inputs:
        _, k, g = W.expr[-pr.f]
        pr = hyp(W.sub(-g, k, item))
    while pr.f > 0:
        pr = hyp(W.expr[pr.f][2])
    f = pr.f
    for _ in range(5):
        f = body(f)
    for _ in range(2):
        f = rest(W.expr[f][2])
    hit = first(rest(body(f)))
    mir = first(hit)
    pat = -W.expr[mir][1]
    assert W.expr[pat][0] == 'E'
    free = W.masks[pat]
    assert free & W.masks[M.I] and free & W.masks[V(2810)]
    assert not free & (W.masks[inputs[18]] | W.masks[M.J] | W.masks[M.A])
    return pat


def insertion():
    pat = template()
    pars, p0 = get_layout()

    @cache
    def insert(a, b):
        if b != W.Z:
            return R(a, b)
        try:
            key, args = parts(a)
        except (ValueError, AssertionError, IndexError):
            return R(a, b)
        if key != 62:
            return R(a, b)
        i, x, t = args
        # The input is packed low digit first.
        return W.sub(W.sub(pat, M.I, i), V(2810), PP.write_pair(suc(p0), t, x))
    return insert


def parameters():
    inputs, p0 = get_layout()
    # The free parameters of the test do not include the current row.
    layout = inputs[:10] + inputs[11:18] + inputs[19:21]
    args = constants()[0]
    args[-2] = p0
    return layout, args
