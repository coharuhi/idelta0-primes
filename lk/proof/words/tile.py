"""Reserve the same initial arithmetic labels as the earlier tiling kit."""
from common import *


def init(path):
    global Z, O, b, n, x, z, y, p, u, v, d, t, m
    setup(path)
    Z, O = W.Z, W.O
    b, n, x, z, y = V(141), V(145), V(142), V(143), V(144)
    p, u, v = V(146), V(147), V(148)
    d, t = twice(b), twice(n)
    m = add(t, n)


def total(F, N, B):
    return Ball(x, N, Bex(y, B, F(x, y)))


def hit(F, N, B):
    return Bex(x, N, Bex(z, N, Bex(y, B, conj(F(x, y), F(z, y), -EQ(x, z)))))


def starting():
    return [LT(Z, b), LE(d, n)]


def source():
    return total(R, d, b), hit(R, d, b)
