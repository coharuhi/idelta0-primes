"""Both endpoint bounds at the very same grafted parent and interval forests."""
from install_interval import *


def parent_width(h, Y):
    q = radix(up(h))
    return mul(floor_size(q), mul(q, Y))


def inputs0():
    h, b, Q, J, r, aux, j, p, i, Y, c, a = vv(3955, 12)
    return [h, b, V(3967), J, Q, Y, j, p, r, i, c, a, aux]


def prove():
    fs = vv(3955, 12)
    h, b, Q, J, r, aux, j, p, i, Y, c, a = fs
    ctx = fs[:6]

    @cache
    def edit(x, v):
        tag, args = locate(x)
        if tag == 319 and len(args) == 2:
            return parent(ctx, suc(j), p, suc(j), i, parent_width(h, Y))(*args, v)
        if tag in (316, 317) and len(args) == 3:
            label, t, k = args
            kind, first, level = (W.O, c, W.Z) if tag == 316 else (twice(W.O), a, c)
            return col(ctx, j, p, i, Y, kind, first, level, label)(t, k, v)
        return R(x, v)
    instanced = expand.copy('paired_projection', edit)
    drift = hyp(statement('drift_closed'))
    distinguish(-W.expr[instanced.f][1], drift.f)
    names = inputs0()
    result = at(use(instanced, drift), *names[:-1])
    return intro(drift.f, gens(names, result))


if __name__ == '__main__':
    run(prove)
