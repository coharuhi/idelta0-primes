"""Supply all earlier answers for one fixed outside assignment."""
from packedpanel import *
import restrictions as G


def remap(i):
    if i in (1200, 1201, 1202, 1203, 2460, 2461, 2462, 2464, 2555):
        return i + 400
    return i


def plug(x, y):
    if y != W.Z:
        return R(x, y)
    try:
        op, args = parts(x)
    except (AssertionError, ValueError, IndexError):
        return R(x, y)
    if op == 3 and len(args) == 2:
        return G.output(*args)
    return R(x, y)


def build():
    G.declare()
    args = [*F.pars[:-1], *BB.params[4:-1]]
    src = at(expand.copy('packedpanel', plug, remap), *args)
    pn, pq = hyp(LT(W.Z, F.n)), hyp(LT(W.Z, F.Q))
    exact = apply(at(reuse.copy('restrictions'), *G.pars), pn, pq)
    req = [W.sub(f, BB.total, F.total) for f in BB.required]
    basis = [*L.frame, *req[4:]]
    q = apply(src, *map(hyp, basis), exact)
    return gens([*args, G.current], intros([*basis, pn.f, pq.f], q))


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(build())
