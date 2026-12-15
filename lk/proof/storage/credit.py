"""Pay the ceiling of a table word from the padded alphabet, with room to spare."""
from price import *
import padding as Pad, heightcost


def ceiling(a):
    t = mul(twice(W.O), a)
    return add(rep(W.O, 2), heightcost.request(t))


def budget():
    Z, O = A.Z, A.O
    k = rep(O, 80)
    four = rep(O, 2)
    a0 = V(2700)
    a = add(a0, Pad.extra())
    size = ceiling(a)
    c = rep(O, 19)
    cost0 = up(c, 19)

    def reach(low, high):
        pr = pa(15, rep(O, low))
        for i in range(low, high):
            pr = le_le(pr, D.in_sum(rep(O, i), rep(O, i)))
        return pr
    pk = pa(6)
    for _ in range(80):
        pk = twice_pos(pk)
    kt = right(flip(pa(10, k)), pa(15, k))
    for _ in range(7):
        kt = le_le(kt, D.factor(pk, D.data(kt)[0]))
    kb = le_le(kt, D.factor(twice_pos(twice_pos(pa(6))), D.data(kt)[0]))
    pb = lt_le(pk, kb)
    big = climb(pb, 80)
    extra = right(pa(3, Pad.extra(), a0), D.in_sum(Pad.extra(), a0))
    enough = le_le(kb, le_le(big, extra))
    bound = le_le(reach(2, 80), enough)
    z = powerbound(le_le(reach(19, 80), kb), 19)
    positive = pb
    for _ in range(19):
        positive = span.pos2(positive)
    cap = le_le(z, le_le(climb(positive, 61), extra))
    assert cap.f == LE(cost0, a)
    # Work with a variable rather than expanding the giant parameter as a polynomial.
    t, y = vv(2701, 2)
    credit = hyp(LE(four, t))
    budget = hyp(LE(y, t))
    pt = lt_le(twice_pos(twice_pos(pa(6))), credit)
    sq = mul(t, t)
    grow = D.factor(pt, t)
    pf = D.factor(twice_pos(twice_pos(pa(6))), t)
    small = le_le(credit, grow)
    six = add(four, twice(O))
    high = le_le(right(P.identity_eq(add(six, rep(O, 1)), rep(O, 3)), D.in_sum(six, rep(O, 1))),
            le_le(left(P.identity_eq(mul(twice(O), four), rep(O, 3)), prod_bound(le_le(D.in_sum(twice(O), twice(O)), credit), credit)), pa(15, sq)))
    charge = add(four, add(up(mul(twice(O), t), 1), y))
    law = P.adjust(plus_bounds(small, plus_bounds(pa(15, up(mul(twice(O), t), 1)), le_le(budget, grow))),
                 charge, mul(six, sq))
    final = le_le(law, prod_bound(high, pa(15, sq)))
    p = apply(at(gens([t, y], intros([credit.f, budget.f], final)), a, cost0), bound, cap)
    assert p.f == LE(size, up(a, 2))
    t = V(2703)
    ht = hyp(LE(up(t, 5), size))
    pos = hyp(LT(Z, t))
    bad = hyp(LT(a, up(t, 3)))
    pa0 = lt_le(pk, enough)
    pt = pos
    for _ in range(3):
        pt = span.pos2(pt)
    for _ in range(2):
        bad = span.sq_strict(bad, pa0, pt)
        pa0, pt = span.pos2(pa0), span.pos2(pt)
    claim = prove_by_contra(LT(a, up(t, 3)), bad, le_le(ht, p))
    return gen(a0, pack(extra, bound, p, gen(t, intros([pos.f, ht.f], claim))))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(budget())
