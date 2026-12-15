"""One-lane version of the short-sum reindexing lemma."""
import mixed_sum as MS
from common import *
import emit_lk


def prove():
    K, c = MS.q, MS.c
    j, v, w = MS.j, MS.v, MS.w
    cols = [MS.Column(MS.array(i, []), c) for i in [54, 55]]
    for col in cols:
        col.prove(None, list(map(hyp, col.pre)))
    a, b = MS.vv(3460, 2)
    point = MS.every(*MS.points(cols, [a, b]), EQ(a, b))
    eq = MS.equality(cols, hyp(point), lambda t, vals: tuple(vals), tuple)
    bounds = [(j, K), (v, suc(c)), (w, suc(c))]
    entry = MS.every(bounds, [cols[0].f(j, v), cols[1].f(j, w)], EQ(v, w))
    pr = intro_all([(j, K), (a, suc(c)), (b, suc(c))], MS.many(hyp(entry), *[(x, hyp(LT(x, u))) for x, u in [(j, K), (a, suc(c)), (b, suc(c))]]))
    return gens(MS.args, intros([*MS.fr, *cols[0].pre, *cols[1].pre, entry], pack(*cols[0].output(), *cols[1].output(), cut(pr, eq))))


if __name__ == '__main__':
    MS.prepare(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
