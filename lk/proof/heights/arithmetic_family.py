"""Insert the bounded arithmetical operation certificates in every field graph."""
from common import *
import records as F, inst as change
from field import vv
import sys
sys.setrecursionlimit(100000)


def address(s, t):
    # The term syntax fixes the operation and its three arguments.
    if W.expr[t][0] != '+' or W.expr[t][2] != W.O:
        return R(s, t)
    a = W.expr[t][1]
    k = '+'
    if W.expr[a][0] == '+' and W.expr[a][2] == W.O:
        a = W.expr[a][1]
        k = '*'
    if W.expr[a][0] != '+' or W.expr[a][1] != W.expr[a][2]:
        return R(s, t)
    term = W.expr[a][1]
    if W.expr[term][0] != '+':
        return R(s, t)
    _, b, x = W.expr[term]
    if W.expr[b][0:2] != ('*', s):
        return R(s, t)
    _, b, y = W.expr[W.expr[b][2]]
    assert _ == '+' and W.expr[b][0:2] == ('*', s)
    z = W.expr[b][2]
    return F.op(s, k, x, y, z)


def prove():
    rename = dict(zip([1200, 1201, 1202, 1203, 1204, 1275, 1278, 1279], [3803, 3804, 3805, 3806, 3807, 3808, 3809, 3816]))
    p = change.copy('family', address, lambda i: rename.get(i, i))
    return gens(vv(1200, 5), p)


if __name__ == '__main__':
    F.begin(sys.argv[1])
    W.finish(prove())
