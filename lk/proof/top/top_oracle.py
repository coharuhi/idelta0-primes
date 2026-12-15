"""Install the arithmetic mask numbering while keeping the leaf predicate open."""
from top_prepare import *
from select_blocks import *
import sys
sys.setrecursionlimit(50000)


def reserved():
    return vv(3962, 6)


def params(fs, idx):
    return [fs[0], fs[1], fs[4], *idx[:3]]


def arithmetic(h, b, Q, n0, m0, H1):
    q, K, D0, A, N, T = dimensions(h, b, Q)
    F = indexing(K, n0, D0, m0, T, H1)
    return A, N, F


def labels(*vs):
    A, N, F = arithmetic(*vs)

    @cache
    def edit(x, v):
        tag, args = locate(x)
        if tag == 4 and len(args) == 1:
            return position(A, args[0], v, F)
        if tag == 236 and len(args) == 3 and v == W.Z:
            return flag(args[2])
        return R(x, v)
    return edit


def rename(j):
    return j + 1190 if 2796 <= j <= 2798 else j


def replace175(name):
    return gens(reserved(), expand.copy(name, labels(*reserved()), rename))


def prove():
    return replace175('pull175')


if __name__ == '__main__':
    run(prove)
