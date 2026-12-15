"""Insert the design prefix sum and the actual binary inputs in the decoder."""
from maskedtable import *
import traces as T0
from locate import guards_of


def configure():
    global price, seed
    G.declare()
    price, seed = vv(2660, 2)
    T0.n, T0.B, T0.L, T0.J, T0.cap = F.n, mul(F.n, F.Q), price, F.J, F.cap
    T0.F, T0.K, T0.H0 = F.B, F.K, F.h
    T0.zero, T0.one = W.Z, W.O


def prefix(t, v):
    a = V(3239)
    b, y = vv(3242, 2)
    read0 = Ball(y, F.cap, IF(T0.cost(F.s, F.J, a, y), EQ(b, y)))
    tree = AND(IF(LT(a, F.n), read0), IF(-LT(a, F.n), EQ(b, W.Z)))
    return W.syntax('S', F.h, F.B, F.U, F.m, F.n, t, v, a, b, tree)


def actual(z, t):
    r = V(2662)
    return Bex(r, F.M, AND(read(seed, t, r), bit(r, z)))


def mapper(x, y):
    try:
        op, args = parts(x)
    except (AssertionError, ValueError, IndexError):
        return R(x, y)
    if op == 1 and len(args) == 2 and y == W.Z:
        return actual(*args)
    if op == 2 and len(args) == 1:
        return prefix(args[0], y)
    return R(x, y)


def ren(i):
    if i in (1200, 1201, 1202, 1203, 2460, 2461, 2462, 2464, 2555, 2510):
        return i + 600
    return i


def build0():
    configure()
    args = [*F.pars[:-1], *BB.params[4:-1], G.current]
    pr = at(expand.copy('maskedtable', mapper, ren), *args)
    hs, out = guards_of(pr)
    return gens([*args, price, seed], intros(hs, out))


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(build0())
