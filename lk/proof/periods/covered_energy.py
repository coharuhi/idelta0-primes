"""Install the centered estimate at every point and every admissible step of the section walk."""
from sized_layout import *
from adaptive_layers import body


def prove(walk, point):
    h, b, m, J, Q, y, j = fields = vv(2217, 7)
    hs = actual_hs(*fields)
    q = radix(up(h))
    K, D0, T = rep(q, 16), rep(q, 13), rep(q, 15)
    M = mul(floor_size(q), y)
    idx = layout_vars(h, b, Q)
    wide = law(walk, *fields, *map(hyp, hs))

    def take(*ar):
        *bounds, data = ar
        extra, old = split(data)
        *pre, counts = split(old, 6)
        params = vv(2067, 4)
        ends, steps = split(at(counts, *params))
        d, z, *neighbors = vv(2612, 10)
        positions = [(d, suc(D0)), (z, M), *[(v, M) for v in neighbors]]
        given, _ = body(steps.f, positions, 10)
        *exs, last = split(apply(many(steps, *slots0(positions)), *map(hyp, given)), 11)
        values = vv(870, 10)
        readings = [(v, suc(mul(T, W.O))) for v in values]
        tests, _ = body(last.f, readings, 10)
        raw = apply(many(last, *slots0(readings)), *map(hyp, tests))
        scalar = law(point, T, *values, hyp(LT(*readings[1])), raw)
        final = intro_all(readings, intros(tests, pair(raw, scalar)))
        augmented = intro_all(positions, intros(given, pack(*exs, final)))
        conclusion = pair(extra, pack(*pre, gens(params, pair(ends, augmented))))
        target = nested(idx, conclusion.f)
        return witness(target, *[v for (x, _), s in zip(idx, bounds) for v in (x, s)], conclusion)
    result = wrap_ex(wide, [x for x, _ in idx], take)
    return gens(fields, intros(hs, result))


if __name__ == '__main__':
    certify(prove)
