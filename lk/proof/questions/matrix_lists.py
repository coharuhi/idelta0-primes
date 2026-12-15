"""All four signed lists are total and single valued on each vertex."""
from matrix_data import *


def prove():
    x, u, c, e, r = vs = vv(1000, 5)
    n = row(x)
    hs = base_rules(x, u, c, e, r)
    base = list(map(hyp, hs))
    shift = split(law(previous('shifted_family'), *vs, *base), 3)[:2]
    all0, one0, _ = split(law(previous('original_signs'), n, u, c, e, r, *base), 3)

    def item(g):
        K = length(x, g)
        if g == 0:
            proofs = shift
        elif g == 3:
            proofs = [all0, one0]
        else:
            i = V(892)
            li = hyp(LT(i, x))
            pos = index(i, g - 1)
            small = small_pos(x, i, li, g - 1)
            proofs = [intro_all([(i, x)], inst(data, pos, small)) for data in (all0, one0)]
        for p, f in zip(proofs, list_rules(K, u, c, matrix_term(x, u, g))):
            distinguish(p.f, f)
        return pair(*proofs)
    return gens(vs, intros(hs, pack(*map(item, range(4)))))


if __name__ == '__main__':
    run(prove)
