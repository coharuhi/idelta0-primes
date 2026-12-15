"""One step of mean drift from the linear indicator paths and the label recurrence."""
from mean_leaves import *


def prove(conditional, point):
    setup_arrays()
    x, u, c, e, r, t, D0, f, eps = vs = mean_parameters()
    hs = [*lazy_hs(*vs), local_witness(x, u, c, r, t, eps)]
    facts = list(map(hyp, hs))
    leaf = law(point, *frame(), *vs, *facts)
    result = law(conditional, *frame(), *vs, *facts[:-1], leaf)
    return gens([*frame(), *vs], intros(hs, result))


if __name__ == '__main__':
    certify(prove)
