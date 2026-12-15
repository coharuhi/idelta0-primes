"""Insert the terminal estimate without changing any choice of code or the scope of any index."""
from terminal_variance import *


def prove(variance0):
    setup_arrays()
    fields, idx, params, _ = coordinates()
    h, b, m, J, Q, Y, j = fields
    fs = [*fields, *idx, *params, *family_vars()[15:]]
    hs = actual_hs(*fields)
    section = hyp(statement('section_bound'))
    known = law(section, *fields, *map(hyp, hs))
    slots = layout_vars(h, b, Q)

    def take(*ar):
        *bounds, provided = ar
        extra, end, each, same, diff, valid, prices, branch0 = split(provided, 8)
        ends, steps, selected = split(at(branch0, *params), 3)
        guards = [*map(hyp, hs), end, each, same, diff, extra]

        def first(data):
            chosen, frame0, all0, second0 = split(data, 4)

            def second(coded):
                full, rule = split(coded)
                paid = law(variance0, *fs, *bank_vars(), *guards, all0, full, rule)
                return pack(full, rule, paid)
            final = open_codes(second0, second, bank_vars())
            return pack(chosen, frame0, all0, final)
        usable = open_codes(selected, first, fs[15:])
        common = gens(params, pack(ends, steps, usable))
        return join_ex(slots, pack(extra, end, each, same, diff, valid, prices, common), *bounds)
    return intro(section.f, gens(fields, intros(hs, wrap_ex(known, idx, take))))


if __name__ == '__main__':
    certify(prove)
