"""One functional approximation rule for the concrete prefix tests."""
from readroot import *


def args():
    return [*constants(), F.code, F.current, F.y, *F.context]


def body():
    i, g = bitdata()

    def replace(x, y):
        return W.sub(g, i, x) if y == W.Z else R(x, y)
    bare = expand.copy('valued', replace)
    call = at(bare, *F.treebase, *F.base0, F.N, F.c)
    guards, out = open0(call, 7)
    hs, root = initial()
    bound = apply(at(reuse.copy('seedcost'), F.h, F.q), hyp(hs[4]), at(D.zgt, F.arith[-2]), hyp(hs[6]))
    assert bound.f == guards[5]
    entry, one, price, ends = split(out, 4)
    h0, read = open0(at(price, F.code, F.wide, F.tl[1]), 2)
    if h0[1] != W.sub(rootform()[1], F.y0, F.y):
        difference(h0[1], W.sub(rootform()[1], F.y0, F.y))
    return gens(args(), intros([*guards[:5], hs[6], guards[6]], cut(bound, out)))


if __name__ == '__main__':
    setup0(sys.argv[1])
    W.finish(body())
