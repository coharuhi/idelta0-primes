"""Install all eight product and eighteen path questions in the actual S481 derivation."""
from section_objects import *


def prove():
    fs = family_vars()
    site0 = Site(fs)
    Q = site0.question()
    seen = set()

    @cache
    def edit(x, v):
        tag, args = locate(x)
        if tag == 237 and len(args) == 6 and v == W.Z:
            seen.add(x)
            return Q(*args)
        return R(x, v)
    print('site', W.total_lines, len(W.expr), flush=True)
    universal = expand.copy('uniform_tests', edit)
    print('sites', len(seen), W.total_lines, len(W.expr), flush=True)
    assert seen
    specialized = at(universal, *fs[:11])
    source = apply(specialized, *map(hyp, site0.site_hs()))
    print('complete', W.total_lines, len(W.expr), flush=True)
    return gens(fs, specialized)


if __name__ == '__main__':
    run(prove)
