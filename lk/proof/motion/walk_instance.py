"""Insert threshold sums and the two affine entries into the 27-test theorem."""
from path_endpoints import *


def other_entry(k, y, v):
    return tagged(275, [k, y], v)


def path_indicator(next0, side, i, j, k, y, t, v):
    return tagged(270 + 2 * int(next0) + side, [i, j, k, y, t], v)


def path_table(next0):
    return lambda i, s, j, k, y, t, v: path_indicator(next0, s, num(i), j, k, y, t, v)


def path_value(frm, q, c, D0, next0, side, i, j, k, y, v):
    def item(k, y, t, v):
        return path_indicator(next0, side, i, j, k, y, t, v)
    return evaluate(cut_limit(q, c), D0, item, k, y, v, frm)


def changed(c, D0, r, t, s):
    return linear(other_entry, c, *coefficients(D0, r, t, s))


def instance_atom(frm, q, c, D0, r, t):
    @cache
    def edit(x, v):
        tag, args = locate(x)
        if tag in (114, 115) and len(args) == 4:
            return path_value(frm, q, c, D0, False, tag - 114, *args, v)
        if tag in (60, 61, 62, 63) and len(args) == 2:
            return path_value(frm, q, c, D0, tag >= 62, tag % 2, num(8), W.Z, *args, v)
        if tag in (64, 65) and len(args) == 2:
            return changed(c, D0, r, t, tag - 64)(*args, v)
        return R(x, v)
    return edit


def prove():
    fs = vv(4052, 9)
    return gens(fs, expand.copy('walk_energy', instance_atom(fs[:4], *fs[4:])))


if __name__ == '__main__':
    run(prove)
