"""Dyadic slots and prefix changes for a bounded decoder graph."""
from common import *
import smooth as S
import descend as E0


def init(path, decoder=None):
    global Z, O, two, B, L, c, i, u, v, p, j, w, f, g, t, z, r, x, b0, leB, dyL, pB, two_le, one_le, d1, d2, half, dbl, order, entry
    E0.init(path)
    Z, O, two = W.Z, W.O, S.two
    B, L, c, i, u, v, p, j, w, f, g, t, z, r, x = map(V, range(400, 415))
    entry = decoder or raw
    b0, leB, dyL = map(hyp, numeric())
    pB = lt_trans(pa(6), b0)
    one_le = lt_le(b0, leB)
    two_le = D.discard(O, L, one_le)
    d1 = S.dy_one()
    half = S.dy_half()
    dbl = S.dy_double()
    d2 = use(at(dbl, O), d1)
    order = spacing()


def numeric():
    return [LT(O, B), LE(B, L), S.dy(L)]


def raw(a, k, s):
    return R(add(mul(k, B), a), s)


def slot(k):
    return AND(LT(k, suc(L)), S.dy(k))


def single(a, k):
    return Ball(u, B, Ball(v, B, chain(entry(a, k, u), entry(a, k, v), EQ(u, v))))


def functional():
    return Ball(c, B, Ball(i, suc(L), IF(S.dy(i), single(c, i))))


def keep(a, k, b):
    return Ball(j, k, IF(S.dy(j), Ball(w, B, IF(entry(a, j, w), entry(b, j, w)))))


def change(a, k, s, b):
    return AND(entry(b, k, s), keep(a, k, b))


def replacement(a, k, s):
    return Bex(p, B, change(a, k, s, p))


def impossible(a, k, s):
    return -replacement(a, k, s)


def missed():
    return Bex(c, B, Bex(i, suc(L), AND(S.dy(i), Bex(u, B, impossible(c, i, u)))))


def closed():
    return Ball(c, B, Ball(i, suc(L), IF(S.dy(i), Ball(u, B, replacement(c, i, u)))))


def exclude(F):
    return Fact(OR(F, -F), frozenset(), line('or', identity(F), F, -F))


def by_cases(F, yes, no):
    return cases(exclude(F), yes(hyp(F)), no(hyp(-F)))


def many(p, *args):
    for a, h in args:
        p = inst(p, a, h)
    return p


def getrow(func, a, k, la, lk, dk):
    return use(many(func, (a, la), (k, lk)), dk)


def same(func, a, k, la, lk, dk, r, s, lr, ls, val, other):
    return apply(many(getrow(func, a, k, la, lk, dk), (r, lr), (s, ls)), val, other)


def update(possible, a, k, s, la, lk, dk, ls):
    return inst(getrow(possible, a, k, la, lk, dk), s, ls)


def preserved(keep_, k, lk, dk, v, lv, d):
    return use(inst(use(inst(keep_, k, lk), dk), v, lv), d)


def full():
    # A hypothetical absence of a missed change is exactly prefix closure.
    lc, li, di, lu = map(hyp, [LT(c, B), LT(i, suc(L)), S.dy(i), LT(u, B)])
    fail = hyp(impossible(c, i, u))
    wit = give(missed(), c, lc, give(Bex(i, suc(L), AND(S.dy(i), Bex(u, B, impossible(c, i, u)))),
            i, li, pair(di, give(Bex(u, B, impossible(c, i, u)), u, lu, fail))))
    put = prove_by_contra(fail.f, wit, hyp(-missed()))
    return intro_all([(c, B), (i, suc(L))], intro(di.f, intro_all([(u, B)], put)))


def spacing():
    # x<y dyadic implies 2x<=y.
    x, y, a = map(V, range(420, 423))
    dx, dy, xy = map(hyp, [S.dy(x), S.dy(y), LT(x, y)])
    prod = apply(at(E0.divide(half), x, y), weak_lt(xy), dx, dy)

    def got(_, val):
        bad = hyp(LE(a, O))
        up = right(pa(10, x), left(val, D.times_l(proj(dx, 0), bad)))
        high = prove_by_contra(bad.f, xy, up)
        return right(val, left(S.by2(x), D.times_l(proj(dx, 0), D.discard(O, a, high))))
    return gens([x, y], intros([dx.f, dy.f, xy.f], get(prod, a, got)))


def pair_rows(possible):
    # Every pair can be read from one row's first two slots.
    left_, right_, a, b = map(V, range(423, 427))
    lo, hi = map(hyp, [LT(left_, B), LT(right_, B)])
    answer = Bex(b, B, AND(entry(b, O, left_), entry(b, two, right_)))

    def first(la, body):
        def second(lb, info):
            found = preserved(proj(info, 1), O, at(D.gt, O), d1, left_, lo, proj(body, 0))
            return give(answer, b, lb, pair(found, proj(info, 0)))
        return get(update(possible, a, two, right_, la, D.bounded_succ(two_le), d2, hi), b, second)
    both = get(update(possible, Z, O, left_, pB, lt_trans(one_le, at(D.gt, L)), d1, lo), a, first)
    return intro_all([(left_, B), (right_, B)], both)
