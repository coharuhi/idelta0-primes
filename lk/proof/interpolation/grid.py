"""One interpolant works simultaneously for every quadratic curve."""
from interpolate import *


def grid():
    d, A, P, j, y, a, b, R, t = vv(1970, 9)
    room = hyp(LT(twice(d), AP.cap))
    dq = hyp(LT(d, AP.q))
    dc = le_lt(D.in_sum(d, d), room)
    ip = use(inst(E0.pieces['interpolate'], d, dc), dq)
    restricted = use(at(E0.pieces['restriction'], d), room)

    def got(lp, fit):
        all_ = inst(restricted, P, lp)
        info = pair(fit, all_)
        return give(Bex(P, AP.K, info.f), P, lp, info)
    proved = get(inst(ip, *karg(A)), P, got)
    return gen(d, intros([room.f, dq.f], S.close([(A, AP.K)], proved)))


if __name__ == '__main__':
    import sys
    load_interp(sys.argv[1], 'interpolate')
    W.finish(S.theorem(pair(E0.prev, grid())))
