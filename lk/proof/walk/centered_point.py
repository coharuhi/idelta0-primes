"""Supply the signed lazy-step guard and the size guard of the pointwise variance inequality."""
from geometry import *
from word_average import total
from moved_layers import conditions


def prove():
    w = V(2255)
    nxt, old, *neighbors = values = vv(870, 10)
    scale, before, after = vv(2256, 3)
    # The point proof orders shears by source, the geometric letters by destination.
    permutation = [1, 0, 3, 2, 4, 5, 6, 7]
    slots = [neighbors[i] for i in permutation]

    def centered(x):
        return [mul(scale, x), before]

    def pack0(seq):
        return [t for x in seq for t in centered(x)]
    lane = vv(1252, 8)
    moved = vv(1268, 24)
    error = V(1301)
    aux = [scale, before, after, *lane, *moved, error]
    cap = add(mul(scale, mul(w, W.O)), before)
    args = [*centered(old), *lane, *pack0(slots[:4]), *moved, *pack0(slots[4:]), cap, error,
          mul(scale, nxt), after, after, before]
    point = at(previous('point_walk'), *args)
    left0, right0, limit, guard = conditions(point, 4)
    h = hyp(LT(old, suc(mul(w, W.O))))
    same = hyp(EQ(mul(num(16), nxt), add(mul(num(8), old), total(neighbors))))
    size = D.add_r(P.scale(scale, last_le(h)), before)
    assert size.f == limit
    a, b = D.data(hyp(guard))
    _, _, derive = setup_normal()

    def side(x, y, e):
        return derive(x, y, P.scale(scale, same_le(e)))
    relation = D.anti(side(a, b, same), side(b, a, flip(same)))
    result = apply(point, hyp(left0), hyp(right0), size, relation)
    estimates = gens(aux, pair(relation, intros([left0, right0], result)))
    return gens([w, *values], intros([h.f, same.f], estimates))


if __name__ == '__main__':
    certify(prove)
