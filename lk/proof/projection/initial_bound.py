"""Pay the comparison between each width-M node and the period-one root."""
from book_access import *


def prove(raw):
    setup_arrays()
    a = first_sample()
    fixed = at(raw, *a.fs, *a.prefix(), a.q, a.w, a.s, a.f, a.section)
    supplied = inputs(fixed)
    tree = hyp(supplied[16])
    lc = hyp(LT(a.section, a.q))
    data = [*a.index_data(), *a.frame_data(), a.given[9], lc, tree, *a.payload(False)]
    result = facts_for(fixed, data)
    return gens(a.fs, intros([*a.common(), lc.f, tree.f], result))


if __name__ == '__main__':
    certify(prove)
