"""Insert the drift bound next to the terminal variance, with the original witnesses."""
from actual_drift import *


def prove(motion):
    setup_arrays()
    fields, idx, params, _ = coordinates()
    h, b, m, J, Q, Y, j = fields
    fs = [*fields, *idx, *params, *family_vars()[15:]]
    hs = actual_hs(*fields)
    section = hyp(statement('variance_closed'))
    known = law(section, *fields, *map(hyp, hs))
    slots = layout_vars(h, b, Q)

    def take(*ar):
        *bounds, provided = ar
        extra, end, each, same, diff, valid, prices, branch0 = split(provided, 8)
        ends, steps, selected = split(at(branch0, *params), 3)
        guards = [*map(hyp, hs), end, each, same, diff, extra]

        def first(data):
            chosen, frame0, all0, second0 = split(data, 4)
            drift = law(motion, *fs, *guards, valid, steps, chosen, prices)
            return pack(chosen, frame0, all0, drift, second0)
        usable = open_codes(selected, first, fs[15:])
        common = gens(params, pack(ends, steps, usable))
        return join_ex(slots, pack(extra, end, each, same, diff, valid, prices, common), *bounds)
    return intro(section.f, gens(fields, intros(hs, wrap_ex(known, idx, take))))


if __name__ == '__main__':
    certify(prove)
