"""Supply the positions used in the one-word overlap representation."""
from panel import *
import panel as F, bitblocks as BB
from common_anchor import parts


def start(path):
    init3(path)
    BB.declare()


def prove():
    def put(x, y):
        try:
            op, args = parts(x)
        except (AssertionError, ValueError, IndexError):
            return R(x, y)
        if op == 4 and len(args) == 1:
            return BB.place(args[0], y)
        return R(x, y)
    target = at(expand.copy('panel', put), *F.pars[:-1], BB.u)
    args = BB.params[:-1] + [F.total]
    req = [W.sub(f, BB.total, F.total) for f in BB.required]
    basis = [*L.frame, *req[4:], F.depends()]
    addresses = apply(at(expand.copy('bitblocks', R, lambda i: {2628: 2557, 2630: 2558, 2629: 2559}.get(i, i)), *args), *map(hyp, req))
    works = apply(target, *map(hyp, L.frame), hyp(Y.dy(BB.u)), *split(addresses), hyp(F.depends()))
    return gens([*F.pars[:-1], *BB.params[4:-1]], intros(basis, works))


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(prove())
