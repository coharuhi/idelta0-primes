"""Insert the two scaled mean entries, a threshold sum and a literal zero into S213."""
from linear_paths import *


def scaled_tree(new, c, D0):
    return linear(other_entry if new else entry, c, D0, W.Z)


def mean_edit(frm, c, D0):
    @cache
    def edit(t, v):
        tag, args = locate(t)
        if tag in (23, 24) and len(args) == 2:
            return scaled_tree(tag == 24, c, D0)(*args, v)
        if tag == 114 and len(args) == 4:
            return rail_value(c, D0, *args, v, rail, frm)
        if tag == 115 and len(args) == 4:
            return EQ(v, W.Z)
        return R(t, v)
    return edit


def prove():
    fs = vv(4052, 6)
    return gens(fs, expand.copy('mean_step', mean_edit(fs[:4], *fs[4:])))


if __name__ == '__main__':
    run(prove)
