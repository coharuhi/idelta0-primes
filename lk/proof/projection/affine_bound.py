"""The affine forest for F(c,0) reads W times the terminal root with the scheduled error."""
from book_access import *


def prove(raw):
    setup_arrays()
    a = first_sample()
    fixed = at(raw, *a.fs, *a.prefix(), a.w, a.s, a.f, a.section)
    forest = hyp(inputs(fixed)[-1])
    data = [*a.index_data(), *a.frame_data(), *a.payload(True), forest]
    result = facts_for(fixed, data)
    return gens(a.fs, intros([*a.common(), forest.f], result))


if __name__ == '__main__':
    certify(prove)
