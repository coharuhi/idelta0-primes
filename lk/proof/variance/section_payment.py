"""Choose both tuples of code parameters before the time and keep all the endpoint laws."""
from all_variances import *


def prove(section, bank, means, variances, payment):
    setup_arrays()
    fields, idx, params, _ = coordinates()
    h, b, m, J, Q, Y, j = fields
    fs = [*fields, *idx, *params, *family_vars()[15:]]
    site = Site(fs)
    hs = actual_hs(*fields)
    known = law(section, *fields, *map(hyp, hs))
    slots = layout_vars(h, b, Q)

    def take(*ar):
        *bounds, provided = ar
        extra, end, each, same, diff, valid, prices, branch0 = split(provided, 8)
        ends, steps, selected = split(at(branch0, *params), 3)
        guards = [*map(hyp, hs), end, each, same, diff, extra]
        for proof, f in zip(guards, site.site_hs()):
            distinguish(proof.f, f)

        def first(data):
            distinguish(data.f, site.selected.f)
            frame0, all0 = split(law(means, *fs, *guards, proj(data, 0)))
            request = law(bank, *fs, *guards)

            def second(coded):
                full = law(variances, *fs, *bank_vars(), *guards, data, prices, coded)
                paid = law(payment, *fs, *bank_vars(), *guards, valid, steps, data, prices, coded)
                return pair(full, paid)
            final = open_codes(request, second, bank_vars())
            return pack(data, frame0, all0, final)
        usable = open_codes(selected, first, fs[15:])
        common = gens(params, pack(ends, steps, usable))
        return join_ex(slots, pack(extra, end, each, same, diff, valid, prices, common), *bounds)
    return gens(fields, intros(hs, wrap_ex(known, idx, take)))


if __name__ == '__main__':
    certify(prove)
