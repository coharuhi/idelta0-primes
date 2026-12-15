"""One common indicator family for the mean after every partial move, for every period."""
from linear_paths import *


class PathSite(Site):
    @cache
    def query(self, p, a, i, j, t, y):
        return moved_test(self.x, self.u, self.c, a, j, y, t, self.loc, self.tree(p))

    def raw(self, p, g, i, j, t, y):
        return select(g, [self.query(p, a, i, j, t, y) for a in range(8)])


def prove():
    fs = family_vars()
    site = PathSite(fs)
    Q = site.question()

    @cache
    def edit(x, v):
        tag, args = locate(x)
        if tag == 237 and len(args) == 6 and v == W.Z:
            return Q(*args)
        return R(x, v)
    universal = expand.copy('uniform_tests', edit)
    print('installed', W.total_lines, len(W.expr), flush=True)
    return gens(fs, at(universal, *fs[:11]))


if __name__ == '__main__':
    run(prove)
