"""Orthogonality of all the original differences of a given tree, using two indicator supplies."""
from original_signs import *
import original_signs as OS


def install(f, rename, terms, signs, expected=None):
    def edit(t, v):
        tag, fields = locate(t)
        if tag == 53 and len(fields) == 3:
            return f(*fields, v)
        return R(t, v)
    raw = at(expand.copy('pair_grid', edit, rename), *terms)
    guards, raw = elims(raw, 15)
    if expected is not None:
        assert guards[11] == expected
    tests, done = elims(apply(raw, *signs), 2)
    return guards, tests, done


def prove():
    n, u, comp, e, root = OS.n, OS.u, OS.comp, OS.e, OS.root
    pre, facts = elims(at(reuse.copy('original_signs'), n, u, comp, e, root), 8)
    external = [PC.h, PC.B, PC.U, PC.m, n, PC.c, n, u, comp, PC.unit, PC.e]
    guards, tests, done = install(DD.components, lambda t: {3300: 938, 3301: 939}.get(t, t), external, split(facts, 3), pre[0])
    return gens([*external[:6], *external[7:], e, root], intros([*pre, *guards[:11], *guards[12:], *tests], done))


if __name__ == '__main__':
    boot_original(sys.argv[1])
    W.finish(prove())
