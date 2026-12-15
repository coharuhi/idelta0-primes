"""Specialize the old field proof graph by graph to formulas with no R."""
from path import *
import path as S


def address(s, t):
    # Parse a structured graph address in the old proof. The result is a
    # formula in arithmetic only. Replay checks every transformed inference.
    if t == W.Z:
        return marked(s)
    u = W.expr[t]
    assert u[0] == '+' and u[2] == W.O
    a = u[1]
    k = '+'
    if W.expr[a][0] == '+' and W.expr[a][2] == W.O:
        k = '*'
        a = W.expr[a][1]
    assert W.expr[a][0] == '+' and W.expr[a][1] == W.expr[a][2]
    _, b, x = W.expr[W.expr[a][1]]
    assert _ == '+' and W.expr[b][0:2] == ('*', s)
    _, b, y = W.expr[W.expr[b][2]]
    assert _ == '+' and W.expr[b][0:2] == ('*', s)
    z = W.expr[b][2]
    return op(s, k, x, y, z)


def prove():
    h, q, U, m = vv(0, 4)
    expanded = at(change.copy('packageproof', address), h, q, U, m)
    s = V(761)
    path_ = close([(s, suc(q))], [], at(S.full, s))
    result = use(expanded, path_)
    return finish_frame(gens([h, q, U, m], result))


if __name__ == '__main__':
    load_path(sys.argv[1], 'path')
    W.finish(prove())
