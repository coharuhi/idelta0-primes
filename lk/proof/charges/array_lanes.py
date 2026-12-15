"""Read the two short sums by address, so no relation for a subarray is assumed."""
from meanbase import *


def prove():
    x, c = vv(2300, 2)
    n = row(x)
    hs = [*guards(n, c), *array(n, c, R)]
    *fr, available, one = map(hyp, hs)
    j, v, w = V(3402), V(3404), V(3405)
    lj = hyp(LT(j, x))

    def select(t, v):
        tag, args = locate(t)
        if tag == 54:
            return R(*args, v)
        if tag in (55, 56):
            return R(index(args[0], tag - 55), v)
        return R(t, v)
    template = at(expand.copy('two_lanes', select), *frame(), x, c)
    lanes = []
    for b in (0, 1):
        a = index(j, b)
        lt = small_pos(x, j, lj, b)
        full = intro_all([(j, x)], inst(available, a, lt))
        same = intro_all([(j, x)], inst(one, a, lt))
        lanes.extend([full, same])
    ready = apply(template, *fr[:7], le_le(short_rows(x), fr[7]), fr[7], available, one, *lanes, lanes[1], lanes[3])
    return gens([*frame(), x, c], intros(hs, ready))


if __name__ == '__main__':
    run(prove)
