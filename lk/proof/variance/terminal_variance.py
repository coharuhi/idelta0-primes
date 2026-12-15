"""Install the arithmetic time series. Its terminal signed value is at most DC² / q^31."""
from variance_sequence import *


def prove(first, sequence):
    setup_arrays()
    walk = Walk(family_vars())

    def edit(x, v):
        tag, args = locate(x)
        if tag in (290, 291) and len(args) == 1:
            return walk.score(args[0], tag - 290, v)
        return R(x, v)
    hs = walk.hs()
    start = law(first, *walk.vs, *map(hyp, hs))
    upper, schedule0 = split(law(sequence, *walk.vs, *map(hyp, hs)))
    result = specialize(expand.copy('clock_decay', edit), [walk.Q, walk.size, walk.E, walk.M],
                      [walk.clock(), start, schedule0])
    x, y = vv(1350, 2)
    idx = ran([x, y], suc(walk.size))
    flags = walk.column(walk.end, x, y)
    term = apply(many(result, *slots0(idx)), *map(hyp, flags))
    small = proj(at(previous('tight_energy'), walk.q, walk.n, walk.c, walk.E, x, y, W.Z, W.Z), 1)
    _, low, length = arithmetic_facts(walk)
    paid = apply(small, low, length, upper, term)
    return gens(walk.vs, intros(hs, intro_all(idx, intros(flags, paid))))


if __name__ == '__main__':
    certify(prove)
