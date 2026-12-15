"""One exact square and diagonal assertion for any list, with no error term at height zero."""
from grid_diagonals import *


def matrix_frame(K, outer, c, D0):
    return [*square_frame(K, outer, c, D0), *guards(cell(c), D0)[-2:]]


def prove():
    n, u, K, c, D0, f, outer = vs = vv(1070, 7)
    y = V(1080)
    hs = [*matrix_frame(K, outer, c, D0), LT(W.Z, u), LT(W.Z, D0),
        *list_rules(K, u, c, signed0), *grid_source(n, u, K, c, D0, f)]
    *fr, price, width, positive, pos, full, one, left0, right0 = map(hyp, hs)
    rows = law(previous('grid_cells'), *frame(), *vs[:6], *fr[:6], price, width, positive, full, one, left0, right0)
    ly = hyp(LT(y, u))
    pairs = [(V(803), K), (V(3402), K)]

    def adapt(t):
        return intro_all(pairs, many(inst(t, y, ly), *slots0(pairs)))
    entries = [adapt(t) for p in split(rows) for t in split(p, 3)]

    def combine0(name):
        source = at(previous(name), *frame(), K, u, c, D0, outer, y)
        for t in [*fr, full, one, ly, *([pos] if name == 'grid_diagonals' else []), *entries]:
            distinguish(-W.expr[source.f][1], t.f)
            source = use(source, t)
        return source
    *lists, A, B = split(combine0('grid_squares'), 6)
    diag = split(combine0('grid_diagonals'))
    d0, d1 = [split(t, 3) for t in diag]
    structure = [*lists, *d0[:2], *d1[:2]]
    all0 = pack(*structure, A, B, d0[-1], d1[-1])
    return gens([*frame(), *vs], intros(hs, intro_all([(y, u)], all0)))


if __name__ == '__main__':
    run(prove)
