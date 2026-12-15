"""Cancellation for each of the 4t terms indexed by a wire, one of two shifts and one of two lanes."""
from fourlanes import *
import fourlanes as L
from shifted_sign import elims
from pairednodes import locate
import inst as expand


def setup(path):
    init(path)
    global count, h, n, u, one, two, zero, i, j, x, y, a, b, r, l, p, t, s, d, w, labels, left0, right0, C, fee, root
    count, u, x, y = vv(3780, 4)
    one, two, zero = W.O, twice(W.O), W.Z
    h = add(count, two)
    n = twice(twice(count))
    left0 = i, p, r, t, l = vv(3784, 5)
    right0 = j, b, s, d, a = vv(3789, 5)
    C, fee, root = vv(3796, 3)


def params(i, p, r, t, l):
    return [add(count, p), suc(t), l, r, add(i, p)]


def prove():
    classif = at(reuse.copy('fourlanes'), count)
    xs, ys = params(*left0), params(*right0)
    universal = at(reuse.copy('shifted_masks'), h, u, C, fee, root, *xs, *ys)
    guards, rule = elims(universal, 8)
    l0, l1 = hyp(label(x, *left0)), hyp(label(y, *right0))

    def generate(vs, f):
        i, p, r, t, l = vs
        _, cp, cr = split(f, 3)
        ls, rs = [D.from_succ(k, one, hyp(LT(k, two))) for k in [l, r]]
        other = trans(pa(3, l, r), cr)
        test = lift(hyp(EQ(l, r)), lambda a: add(r, a))

        def none(eq):
            return prove_by_contra(EQ(l, r), H(combine(flip(cr), P.both(flip(eq), trans(hyp(EQ(l, r)), flip(eq)), add), pa(1, zero)), pa(6)), pa(15, zero))

        def some(pos):
            doubled = P.plus(use(pa(7, r), pos), use(pa(7, r), pos))
            bound = right(combine(flip(test), cr), doubled)
            return prove_by_contra(EQ(l, r), at(D.gt, one), bound)
        neq = caseZero(r, none, some)
        identity = trans(P.identity_eq(add(add(count, p), suc(t)), add(count, suc(add(p, t)))),
                       lift(cp, lambda k: add(count, suc(k))))
        return [ls, rs, neq, at(D.zgt, t), identity, other, add_lt(hyp(LT(i, count)), p)]
    both0 = apply(rule, *generate(left0, l0), *generate(right0, l1))
    *first, claim = split(both0, 5)
    coordinates = [(x, n), (y, n), *bounds(left0), *bounds(right0)]
    ident = apply(many(split(classif, 3)[2], *[(k, hyp(LT(k, b))) for k, b in coordinates]), l0, l1)
    different = hyp(-EQ(x, y))
    test = W.expr[claim.f][1]
    same = apply(ident, *split(hyp(test)))
    distinct = prove_by_contra(test, same, different)
    result = pack(*first, intro(different.f, use(claim, distinct)))
    all_ = intro_all(coordinates, intros([l0.f, l1.f], result))
    return gens([count, u, C, fee, root], intros(guards, pair(classif, all_)))


if __name__ == '__main__':
    setup(sys.argv[1])
    W.finish(prove())
