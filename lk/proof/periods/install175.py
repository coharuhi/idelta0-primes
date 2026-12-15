"""Specialize the entire S175 comparison derivation to an independently chosen decoder.

The thirteen parameters in front are fresh variables. No choice in the inner
theorem is used to set these parameters. A later universal instantiation will
identify them with the arithmetic layout furnished by plan175.
"""
from source175 import *


def question(a, b, y):
    return tagged(236, [a, b, y], W.Z)


def spare():
    return vv(4032, 8) + vv(4045, 5)


def oracle(fs, A=mask_at, test=question):
    n, m, *layout0 = fs
    B = placement(layout0[:4], layout0[4:])
    u = layout0[6]
    return lambda a, b, z: decoded(n, m, u, A, B, lambda y: test(a, b, y), z)


def adapter(F):
    @cache
    def change(t, v):
        tag, args = locate(t)
        if tag == 11 and len(args) == 5 and v == W.Z:
            a, b, _, _, z = args
            return F(a, b, z)
        return R(t, v)
    return change


def prove():
    fs = spare()
    specialized = expand.copy('common175', adapter(oracle(fs)))
    return gens(fs, specialized)


if __name__ == '__main__':
    run(prove)
