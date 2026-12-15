"""One-step energy inequality from a lazy labeled step and concrete small indicator trees."""
from realize_data import *


def prove(energy, supplied):
    setup_arrays()
    vs = parameters0()
    q, x, u, c, e, r, t, D0, f, outer, eps = vs
    hs = [*received(*vs), local_witness(x, u, c, r, t, eps)]
    price, data = split(law(supplied, *frame(), *vs, *map(hyp, hs)))
    theorem = walk_at(energy, *vs)
    requires, _ = premise_list(theorem)
    result = apply(theorem, *split(data, len(requires)))
    return gens([*frame(), *vs], intros(hs, pair(price, result)))


if __name__ == '__main__':
    certify(prove)
