"""Remove the letter hypotheses from every site of the sixteen-column lazy count."""
from sized_gates import *


def prove(instance, supply):
    h, b, m, J, Q, y = vv(2040, 6)
    q = radix(up(h))
    n = rep(q, 13)
    M = mul(floor_size(q), y)
    hs = rank_hyp(h, b, m, J, Q, y)
    ready, named = split(law(supply, h, b, m, J, Q, y, *map(hyp, hs)))
    inputs = split(ready, 21)
    ends, steps = split(law(instance, *scale(h, b, m), q, Q, J, b, y, *inputs))
    d, x, *neighbors = vv(2612, 10)
    idx = [(d, suc(n)), (x, M), *[(v, M) for v in neighbors]]
    flags = [dy(d), LE(mul(num(16), rep(d, 2)), rep(q, 15)), *[edge(k, M, x, v) for k, v in enumerate(neighbors, 8)]]
    digits = split(at(named, x), 16)
    gates = [*digits[:8], *[use(proj(at(digits[k], v), 0), hyp(flags[k - 6])) for k, v in enumerate(neighbors, 8)]]
    result = apply(many(steps, *slots0(idx)), *map(hyp, flags[:2]), *gates)
    count = intro_all(idx, intros(flags, result))
    return gens([h, b, m, J, Q, y], intros(hs, pair(ends, count)))


if __name__ == '__main__':
    certify(prove)
