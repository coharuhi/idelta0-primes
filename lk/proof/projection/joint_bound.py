"""Install both S554 mean and variance families in the aligned intersection comparison."""
from book_access import *


def paired(a, b):
    return [*a.common(), b.ends.f, b.means.f, a.variances0.f, b.variances0.f]


def prove(raw):
    setup_arrays()
    a, b = actuals()
    p, r = vv(2495, 2)
    args = all_arguments()
    fixed = at(raw, *args, *a.prefix(), a.w, a.s, a.f, a.section, a.D, a.size, mul(a.L, a.f), p, r)
    forest = hyp(inputs(fixed)[27])
    data = [*a.index_data(), *a.frame_data(), *a.payload(True), *b.payload(True), forest]
    roots = []
    idx = ran([p, r], suc(a.c))
    for sample, (value, bound) in zip([a, b], slots0(idx)):
        _, _, laws, leaf = sample.total_variance()
        reading = hyp(sample.mean(a.n, W.Z, value))
        roots.append(reading.f)
        square0 = law(leaf, value, bound, reading)
        data.extend([*split(laws, 4), last_le(bound), reading, square0])
    result = facts_for(fixed, data)
    output = intro_all(idx, intros(roots, result))
    return gens(args, intros([*paired(a, b), forest.f], output))


if __name__ == '__main__':
    certify(prove)
