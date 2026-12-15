"""Generate bounded inductions for linear inequalities of short sums."""
from prefix_table import *
import prefix_table as S


def setup(path):
    init(path)
    global j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full
    q, c, j, x, v, w, i, t = vv(3400, 8)
    Z, O = W.Z, W.O
    fr, h, B, U, m, args, room = S.fr, S.h, S.B, S.U, S.m, S.args, S.room
    small, full = suc(c), suc(room)


def bounds(vs, b):
    return [(x, b) for x in vs]


def bring(target, eqs, values, pr):
    # Transport a tuple along individual equations. Each right side is a fresh variable.
    for index, f in enumerate(eqs):
        def replace(s):
            rest = values.copy()
            rest[index] = s
            return target(rest)
        pr = rw(f, replace, pr)
        values[index] = D.data(f)[1]
    return pr


def lift_all(fs, facts, source, goal, step, first=None):
    """goal(t,vs) and step(vs) are lists of pairs (lhs,rhs)."""
    L = len(fs)
    before = vv(3420, L)
    current = vv(3440, L)
    terms = vv(3460, L)

    def leq(lst):
        return conj(*[LE(a, b) for a, b in lst])

    def target(t, vs):
        return leq(goal(t, vs))

    def node(t, a):
        return [scan(f, t, v) for f, v in zip(fs, a)]

    def inv(t):
        return every(bounds(current, full), node(t, current), target(t, current))

    def body(t):
        return IF(LE(t, q), inv(t))

    def at0(f):
        return [hyp(LT(x, full)) for x in f]
    firsts = [flip(use(inst(row[4], r, lr), hyp(g))) for row, r, lr, g in zip(facts, current, at0(current), node(Z, current))]
    trivial = first or pack(*[same_le(P.identity_eq(a, b)) for a, b in goal(Z, [Z] * L)])
    start = bring(lambda vals: target(Z, vals), firsts, [Z] * L, trivial)
    base = intro(LE(Z, q), intro_all(bounds(current, full), intros(node(Z, current), start)))
    long = hyp(LE(suc(j), q))
    lj = lt_le(at(D.gt, j), long)
    old = use(hyp(body(j)), weak_lt(lj))

    def combine_all(lbs):
        lp, lt = lbs[:L], lbs[L:]
        prev = [hyp(f) for f in node(j, before)]
        fresh = [hyp(f(j, t)) for f, t in zip(fs, terms)]
        oldlaw = apply(many(old, *zip(before, lp)), *prev)
        atj = apply(many(source, (j, lj), *zip(terms, lt)), *fresh)
        count = len(goal(j, before))

        def pieces(p):
            return split(p, count) if count > 1 else [p]
        plus = [add(a, b) for a, b in zip(before, terms)]
        totals = [P.adjust(P.plus(a, b), l, r) for a, b, (l, r) in zip(pieces(oldlaw), pieces(atj), goal(suc(j), plus))]
        equations = []
        for index, row in enumerate(facts):
            ff = many(row[5], (j, lj), (current[index], at0(current)[index]), (before[index], lp[index]), (terms[index], lt[index]))
            equations.append(flip(apply(ff, hyp(node(suc(j), current)[index]), prev[index], fresh[index])))
        return bring(lambda vals: target(suc(j), vals), equations, plus, pack(*totals))

    def inside(idx, lbs):
        if idx == 2 * L:
            return combine_all(lbs)
        f = at(facts[idx][2], j) if idx < L else inst(facts[idx - L][0], j, lj)
        return get(f, (before + terms)[idx], lambda lx, g: cut(g, inside(idx + 1, [*lbs, lx])))
    next0 = intro(long.f, intro_all(bounds(current, full), intros(node(suc(j), current), inside(0, []))))
    return use(at(induction(j, body(j), base, next0), q), pa(15, q))


def pointwise(fs, step):
    terms = vv(3460, len(fs))
    return every([(j, q), *bounds(terms, small)], [f(j, t) for f, t in zip(fs, terms)], conj(*[LE(a, b) for a, b in step(terms)]))


def rowfacts(f, g0, g1):
    return [g0, g1, *prefix(f, list(map(hyp, fr)), g0, g1)]


def demo():
    alpha, beta, fee = vv(3480, 3)
    fs = [array(i, []) for i in [25, 26]]
    facts = [rowfacts(f, *map(hyp, single(f))) for f in fs]

    def goal(t, ys):
        return [(mul(alpha, ys[0]), add(mul(beta, ys[1]), mul(t, fee)))]

    def step(ys):
        return [(mul(alpha, ys[0]), add(mul(beta, ys[1]), fee))]
    g = hyp(pointwise(fs, step))
    proof = lift_all(fs, facts, g, goal, step)
    return gens([*args, alpha, beta, fee], intros([*fr, *single(fs[0]), *single(fs[1]), g.f], proof))


if __name__ == '__main__':
    setup(sys.argv[1])
    W.finish(demo())
