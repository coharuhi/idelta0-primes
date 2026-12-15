"""Install the canonical node in the bounded decoding proof."""
from top_select import *
from decoded_blocks import *


def selected(xs):
    h, b, _, _, Q = top_parameters()
    return at(hyp(W.expr[statement('top_select')][2]), h, b, Q, *xs)


def read_block(have):
    """Read the relation below the availability clause of an aligned tree."""
    t, k, v = vv(1310, 3)
    p = parts(have, 4)[0]
    for j in range(2):
        p = W.expr[-W.expr[-p][2]][2]
    p = W.expr[W.expr[p][2]][2]
    assert W.expr[p][:2] == ('E', v)
    val = parts(W.expr[p][2], 2)[1]

    @cache
    def read(w, l, a):
        return W.sub(W.sub(W.sub(val, t, w), k, l), v, a)
    return read


def canonical_reader():
    xs = design_names()
    p = selected(xs)
    u = V(852)
    raw = at(hyp(W.expr[p.f][2]), u)
    val = read_block(W.expr[raw.f][2])

    @cache
    def fresh(inputs, t, k, v):
        f = val(t, k, v)
        for x, y in zip(xs, inputs):
            if x != y:
                f = W.sub(f, x, y)
        return f
    return lambda args, t, k, v: fresh(tuple(args), t, k, v)


def prove():
    h, b, m, J, Q = top_parameters()
    graph = canonical_reader()

    @cache
    def edit(x, v):
        tag, args = locate(x)
        if tag == 335 and len(args) == 26:
            return graph(args[:24], *args[24:], v)
        assert tag == 330 and len(args) == 1
        return R(x, v)
    return gens([h, b, Q], expand.copy('decoded_blocks', edit, lambda j: 3114 if j == 2000 else j))


if __name__ == '__main__':
    run(prove)
