"""Install the arithmetic mask layout, mean entries, and eight threshold trees throughout S542."""
from linear_rows import *
from section_instance import time_var, periods


def prove():
    fs = family_vars()
    site = PathSite(fs)
    T = site.bank(read_rows(site))
    d = time_var()
    p, q = periods(d)
    numeric = linear_bank(T, p)

    @cache
    def edit(x, v):
        tag, args = locate(x)
        if tag in (23, 275) and len(args) == 2:
            return site.tree(p if tag == 23 else q)(*args, v)
        if tag == 4 and len(args) == 1:
            return site.loc(*args, v)
        if tag == 296 and len(args) == 5:
            return numeric(*args, v)
        return R(x, v)
    return gens([*fs, *bank_vars(), d], expand.copy('drift_local', edit))


if __name__ == '__main__':
    run(prove)
