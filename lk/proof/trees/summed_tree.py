"""Sum q trees along a common edge relation. Also transport the constant-root law."""
from collect import *
import collect as C
from pairednodes import locate
import inst as expand


def boot(path):
    setup(path)
    global n, u, k, y, l, r, a, b, d, v, s, t, Z, O, fr, h, B, U, m, args, room, q, c, small, full, j, e, x, w
    n, u, k, y, l, r, a, b, d, v, s, t = vv(3300, 12)
    Z, O, fr, h, B, U, m, args, room, q, c, small, full, j = C.Z, C.O, C.fr, C.h, C.B, C.U, C.m, C.args, C.room, C.q, C.c, C.small, C.full, C.j
    e, x, w = V(3490), C.x, C.w


def f(k, z):
    return array(25, [k, z])


def g(k, z, t):
    return scan(f(k, z), q, t)


def array_props():
    first, unique = single(f(k, y))
    top = every([(j, q), (y, u), (a, small), (b, small)], [f(n, y)(j, a), f(n, Z)(j, b)], EQ(a, b))
    a0, e0, b0 = vv(3460, 3)
    values = [f(suc(k), y)(j, a0), f(k, l)(j, e0), f(k, r)(j, b0)]
    link = every([(j, q), (a0, small), (e0, small), (b0, small)], values, pairlaw(a0, e0, b0, e))
    branch = every([(k, n), (y, u), (l, u), (r, u)], [edge(k, y, l, r)], link)
    return [Ball(k, suc(n), Ball(y, u, pr)) for pr in (first, unique)] + [branch, top]


def results():
    available = Ball(k, suc(n), Ball(y, u, Bex(a, full, g(k, y, a))))
    same = every([(k, suc(n)), (y, u), (a, full), (b, full)], [g(k, y, a), g(k, y, b)], EQ(a, b))
    law = every([(k, n), (y, u), (l, u), (r, u), (a, full), (b, full), (d, full)],
              [edge(k, y, l, r), g(suc(k), y, a), g(k, l, b), g(k, r, d)], pairlaw(a, b, d, mul(q, e)))
    top = every([(y, u), (a, full), (b, full)], [g(n, y, a), g(n, Z, b)], EQ(a, b))
    return [available, law, same, top]


def install(pr, terms, vals):
    return apply(many(pr, *[(a, hyp(LT(a, full))) for a in terms]), *map(hyp, vals))


def atnode(t0, lt0, z, lz, ready, same):
    return rowfacts(f(t0, z), *[many(pr, (t0, lt0), (z, lz)) for pr in (ready, same)])


def prove():
    assumptions = array_props()
    ready, same, step, top = map(hyp, assumptions)
    pos = hyp(LT(Z, u))
    lk, ly, ll, lr = map(hyp, [LT(k, n), LT(y, u), LT(l, u), LT(r, u)])

    def node(t0, lt0, z, lz):
        return atnode(t0, lt0, z, lz, ready, same)
    knots = node(k, hyp(LT(k, suc(n))), y, ly)

    def create(la, val):
        return give(Bex(a, full, g(k, y, a)), a, la, val)
    available = intro_all([(k, suc(n)), (y, u)], get(at(knots[2], q), a, create))
    one = install(at(knots[3], q), [a, b], [g(k, y, a), g(k, y, b)])
    unique = intro_all([(k, suc(n)), (y, u), (a, full), (b, full)], intros([g(k, y, a), g(k, y, b)], one))
    low = lt_trans(lk, at(D.gt, n))
    high = le_lt(D.discard(k, n, lk), at(D.gt, n))
    facts = [node(suc(k), high, y, ly), node(k, low, l, ll), node(k, low, r, lr)]

    def goal(t, ys):
        h, p, s = ys
        return [(twice(h), add(add(p, s), twice(mul(t, e)))), (add(p, s), add(twice(h), twice(mul(t, e))))]

    def piece(ys):
        h, p, s = ys
        return [(twice(h), add(add(p, s), twice(e))), (add(p, s), add(twice(h), twice(e)))]
    fs = [f(suc(k), y), f(k, l), f(k, r)]
    br = hyp(edge(k, y, l, r))
    inside = use(many(step, (k, lk), (y, ly), (l, ll), (r, lr)), br)
    assert inside.f == pointwise(fs, piece)
    joint = lift_all(fs, facts, inside, goal, piece)
    vals = [g(suc(k), y, a), g(k, l, b), g(k, r, d)]
    total = install(joint, [a, b, d], vals)
    local = intro_all([(k, n), (y, u), (l, u), (r, u), (a, full), (b, full), (d, full)], intros([br.f, *vals], total))
    originals = [f(n, y), f(n, Z)]
    rootfacts = [node(n, at(D.gt, n), h, lh) for h, lh in [(y, ly), (Z, pos)]]
    m0, m1 = vv(3460, 2)
    eqs = [originals[0](j, m0), originals[1](j, m1)]
    eq0 = apply(many(top, (j, hyp(LT(j, q))), (y, ly), (m0, hyp(LT(m0, small))), (m1, hyp(LT(m1, small)))), *map(hyp, eqs))
    pair0 = intro_all([(j, q), (m0, small), (m1, small)], intros(eqs, pair(same_le(eq0), same_le(flip(eq0)))))

    def bothways(vs):
        return [vs, vs[::-1]]
    sums0 = lift_all(originals, rootfacts, pair0, lambda t, vs: bothways(vs), bothways)
    topdata = [g(n, y, a), g(n, Z, b)]
    equal = D.anti(*split(install(sums0, [a, b], topdata)))
    constant = intro_all([(y, u), (a, full), (b, full)], intros(topdata, equal))
    answers = [available, local, unique, constant]
    assert [pr.f for pr in answers] == results()
    return gens([*args, n, u, e], intros([*fr, pos.f, *assumptions], pack(*answers)))


if __name__ == '__main__':
    boot(sys.argv[1])
    W.finish(prove())
