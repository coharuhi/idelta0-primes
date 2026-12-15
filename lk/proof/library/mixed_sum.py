"""Columns can use different digit bounds. Sum any affine linear identity by bounded induction."""
from collect import *
import collect as C
from contextlib import contextmanager


def prepare(path):
    setup(path)
    global j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full
    j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full = C.j, C.x, C.v, C.w, C.Z, C.O, C.fr, C.h, C.B, C.U, C.m, C.args, C.room, C.q, C.c, C.small, C.full


@contextmanager
def settings(limit, idx):
    # This only changes the Python notation used to print terms and proof lines.
    saved = S.c, S.i, S.t, S.room
    try:
        S.c = limit
        S.i, S.t = vv(idx, 2)
        S.room = mul(q, limit)
        yield
    finally:
        S.c, S.i, S.t, S.room = saved


class Column:
    def __init__(self, f, limit, idx=3406):
        self.f, self.limit, self.idx = f, limit, idx
        self.small = suc(limit)
        self.full = suc(mul(q, limit))
        with settings(limit, idx):
            self.pre = single(f)

    def val(self, t, b):
        with settings(self.limit, self.idx):
            return scan(self.f, t, b)

    def prove(self, le, proofs):
        large = hyp(fr[6])
        height = W.expr[D.data(large)[0]][1]
        space = large if le is None else le_lt(P.scale(height, le), large)
        gr = [*map(hyp, fr[:6]), space, hyp(fr[7])]
        with settings(self.limit, self.idx):
            res = prefix(self.f, gr, *proofs)
        self.facts = [*proofs, *res]
        return self

    def output(self):
        return [at(self.facts[i], q) for i in [2, 3]]


def points(cols, vs):
    cut = [(i, o.small) for i, o in zip(vs, cols)]
    return [(j, q), *cut], [o.f(j, i) for i, o in zip(vs, cols)]


def equality(cols, atpoint, shape, point):
    # shape(t, xs) and point(xs) give the two sides at a prefix and at a single cell.
    L = len(cols)
    before, current, terms = [vv(s, L) for s in (3420, 3440, 3460)]

    def node(t, vs):
        return [r.val(t, b) for r, b in zip(cols, vs)]
    bs = [(r, k.full) for r, k in zip(current, cols)]
    lits = [hyp(LT(s, b)) for s, b in bs]

    def inv(t):
        return every(bs, node(t, current), EQ(*shape(t, current)))

    def target(t):
        return IF(LE(t, q), inv(t))
    firsts = [flip(use(inst(o.facts[4], r, lr), hyp(g))) for o, r, lr, g in zip(cols, current, lits, node(Z, current))]
    start = bring(lambda vals: EQ(*shape(Z, vals)), firsts, [Z] * L, P.identity_eq(*shape(Z, [Z] * L)))
    base = intro(LE(Z, q), intro_all(bs, intros(node(Z, current), start)))
    long = hyp(LE(suc(j), q))
    lj = lt_le(at(D.gt, j), long)
    old = use(hyp(target(j)), weak_lt(lj))

    def combine_all(lbs):
        lp, lt = lbs[:L], lbs[L:]
        prev = [hyp(f) for f in node(j, before)]
        fresh = [hyp(o.f(j, r)) for o, r in zip(cols, terms)]
        oldlaw = apply(many(old, *zip(before, lp)), *prev)
        atj = apply(many(atpoint, (j, lj), *zip(terms, lt)), *fresh)
        assert atj.f == EQ(*point(terms))
        plus = [add(a, b) for a, b in zip(before, terms)]
        total = P.both(oldlaw, atj, add)
        l, r = shape(suc(j), plus)
        a, b = D.data(total)
        total = combine(P.identity_eq(l, a), total, P.identity_eq(b, r))
        eqs = []
        for i, col in enumerate(cols):
            ff = many(col.facts[5], (j, lj), (current[i], lits[i]), (before[i], lp[i]), (terms[i], lt[i]))
            eqs.append(flip(apply(ff, hyp(node(suc(j), current)[i]), prev[i], fresh[i])))
        return bring(lambda vals: EQ(*shape(suc(j), vals)), eqs, plus, total)

    def inside(idx, lbs):
        if idx == 2 * L:
            return combine_all(lbs)
        f = at(cols[idx].facts[2], j) if idx < L else inst(cols[idx - L].facts[0], j, lj)
        return get(f, (before + terms)[idx], lambda lx, g: cut(g, inside(idx + 1, [*lbs, lx])))
    step = intro(long.f, intro_all(bs, intros(node(suc(j), current), inside(0, []))))
    return use(at(induction(j, target(j), base, step), q), pa(15, q))


def linear(cols, A, B, src):
    def point(vs):
        x, y, z = vs
        return z, add(mul(A, x), mul(B, y))
    return equality(cols, src, lambda t, vs: point(vs), point)


def prove():
    p, r, a, b = vv(800, 4)
    cols = [Column(array(tag, []), limit) for tag, limit in zip((48, 49, 50), (p, p, r))]
    low, high = map(hyp, [LE(p, c), LE(r, c)])
    for col, le in zip(cols, [low, low, high]):
        col.prove(le, list(map(hyp, col.pre)))
    vs = vv(3460, 3)
    given = every(*points(cols, vs), EQ(vs[2], add(mul(a, vs[0]), mul(b, vs[1]))))
    result = linear(cols, a, b, hyp(given))
    hs = [*fr, low.f, high.f, *[i for col in cols for i in col.pre], given]
    records = [i for col in cols for i in col.output()]
    return gens([*args, p, r, a, b], intros(hs, pack(*records, result)))


if __name__ == '__main__':
    prepare(sys.argv[1])
    W.finish(prove())
