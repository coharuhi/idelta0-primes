"""Install the actual layout, mean trees and common test code in S513."""
from usable_trees import *


def time_var():
    return V(3203)


def periods(d):
    p = rep(d, 2)
    return [p, mul(num(16), p)]


def instance_parameters(site, r, t):
    return [*site.frame, site.q, site.x, site.u, site.c, site.e, r, t, site.D, site.f, site.outer, site.eps]


def instance_edit(site, bank, steps):
    T = [site.tree(p) for p in steps]

    @cache
    def edit(x, v):
        tag, args = locate(x)
        if tag == 4 and len(args) == 1:
            return site.loc(*args, v)
        if tag in (23, 275) and len(args) == 2:
            return T[tag == 275](*args, v)
        if tag is not None and 116 <= tag < 124 and len(args) == 5:
            k, y, i, j, t = args
            return bank(steps[0], role(tag - 116), i, j, t, k, y, v)
        if tag in (270, 271, 272, 273) and len(args) == 5:
            i, j, k, y, t = args
            return bank(steps[int(tag >= 272)], path_id(i, tag % 2), W.Z, j, t, k, y, v)
        return R(x, v)
    return edit


def prove():
    fs = family_vars()
    site = Site(fs)
    bank = site.bank(read_all(site))
    d = time_var()
    item = expand.copy('local_energy', instance_edit(site, bank, periods(d)))
    print('installed', W.total_lines, len(W.expr), flush=True)
    return gens([*fs, *bank_vars(), d], item)


if __name__ == '__main__':
    run(prove)
