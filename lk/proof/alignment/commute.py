"""A bit flip commutes with every fixed mask."""
from halves import *


def prove():
    n, d, x, y, u, v, j = vv(2348, 7)
    j = V(2450)

    def mask(t):
        return R(t, W.Z)
    f = hyp(change(n, d, x, y))
    g = hyp(graph(n, mask, x, u))
    h = hyp(graph(n, mask, y, v))
    lj, dj = hyp(LT(j, n)), hyp(Y.dy(j))
    lines = [use(inst(p, j, lj), dj) for p in (f, g, h)]
    goal = iff(bit(j, v), xor(bit(j, u), EQ(j, d)))
    pr = boole(goal, [bit(j, a) for a in (x, y, u, v)] + [EQ(j, d), mask(j)], *lines)
    return gens([n, d, x, y, u, v], intros([f.f, g.f, h.f], intro_all([(j, n)], intro(dj.f, pr))))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(prove())
