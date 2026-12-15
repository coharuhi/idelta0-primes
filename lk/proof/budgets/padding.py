"""Pay the fixed minimum width by increasing the test alphabet for every input."""
from budgets import *
import budgets as F, heightcost


def cap(t):
    z = W.O
    for _ in range(8):
        z = mul(t, z)
    return mul(twice(twice(W.O)), z)


def extra():
    return up(cap(rep(W.O, 80)), 80)


def theorem():
    O, Z = F.O, F.Z
    a, h = vv(2425, 2)
    k = rep(O, 80)
    B = cap(k)
    P0 = add(twice(twice(O)), heightcost.request(mul(twice(O), add(a, extra()))))
    j = V(3)
    g = V(332)

    def fits(u):
        b = cap(u)
        return AND(Y.dy(u), Bex(j, b, conj(*span.frame(u, b, P0, j))))
    maximal = hyp(W.A(g, IF(fits(g), LE(g, h))))
    # Identify the threshold (2^10)^8 with 2^80 by distributing one factor at a time.
    ix = 10
    eq = refl(F.low)
    for _ in range(3):
        t = rep(O, ix)
        pr = pa(10, t)
        cur = O
        for _ in range(ix):
            pr = trans(pa(14, t, cur, cur), lift(pr, twice))
            cur = twice(cur)
        eq = trans(lift(eq, lambda s: mul(s, s)), pr)
        ix *= 2
    assert eq.f == EQ(F.threshold, k)
    K = Y.dy_one()
    for _ in range(80):
        K = use(at(F.dbl, D.data(proj(K, 0))[1]), K)
    pk = proj(K, 0)
    product = Y.products()
    radix = Y.dy_one()
    for _ in range(8):
        radix = use(at(use(at(product, k), K), D.data(proj(radix, 0))[1]), radix)
    for _ in range(2):
        radix = use(at(F.dbl, D.data(proj(radix, 0))[1]), radix)
    four = twice(twice(O))
    t = O
    for _ in range(8):
        t = mul(k, t)
    w = V(2427)
    law = at(gen(w, P.identity_eq(twice(twice(w)), mul(four, w))), t)
    db = rw(law, Y.dy, radix)
    pb = proj(db, 0)
    # 2k < B
    a0 = O
    le = right(flip(pa(10, k)), pa(15, k))
    for _ in range(7):
        a0 = mul(k, a0)
        le = le_le(le, D.factor(pk, a0))
    tt = plus_bounds(le, le)
    strict = lt_le(twice_pos(pk), tt)
    gt = H(law, le_lt(tt, add_pos_left(twice(t), strict)))
    size = le_lt(D.plus_l(k, use(pa(7, k), pk)), gt)
    large = lt_trans(lt_le(at(D.gt, O), D.add_r(use(pa(7, k), pk), O)), size)
    # The padded budget exceeds B^(2^80).
    broad = add(a, extra())
    eb = right(pa(3, extra(), a), D.in_sum(extra(), a))
    twob = mul(twice(O), broad)
    ec = le_le(eb, D.factor(twice_pos(pa(6)), broad))
    pos = pb
    for _ in range(80):
        pos = span.pos2(pos)
    et = le_le(ec, D.factor(lt_le(pos, ec), twob))
    e0 = add(mul(twob, twob), up(rep(O, 19), 19))
    available = le_le(le_le(et, D.in_sum(mul(twob, twob), up(rep(O, 19), 19))),
                       right(pa(3, e0, four), D.in_sum(e0, four)))
    assert available.f == LE(extra(), P0)
    # Start at rank 1 and double the height 80 times.
    tall = reuse.copy('tall')
    ranks.B, ranks.m = B, j

    def got(lj, pre):
        eqb = trans(flip(pre), pa(3, O, j))
        small = use(at(D.pred, k, j), H(eqb, size))
        v, r = V(280), V(281)
        tag = trans(pa(3, B, O), lift(flip(pa(10, B)), lambda t: add(O, t)))
        part = flip(trans(lift(trans(pa(9, j), refl(Z)), lambda t: add(t, O)), Y.zero_l(O)))
        evidence = AND(EQ(add(B, v), add(O, mul(B, v))), Bex(r, suc(B), EQ(v, add(mul(j, r), O))))
        rank = pair(db, give(Bex(v, suc(B), evidence), O, lt_trans(large, at(D.gt, B)), pair(tag,
              give(W.sub(W.expr[-evidence][2] * -1, v, O), Z, at(D.zgt, B), part))))
        past = give(ranks.present(O, B), B, at(D.gt, B), rank)
        ok = [small]
        for j0 in reversed(range(80)):
            t0 = rep(O, j0)
            ok.insert(0, le_lt(D.in_sum(t0, t0), ok[0]))
        for ix in range(80):
            past = apply(at(tall, rep(O, ix), B, up(B, ix), j), ok[ix], eqb, db, past)

        def inside(lx, rx):
            found = le_le(D.from_succ(V(2428), extra(), lx), available)
            return give(ranks.present(k, P0), V(2428), D.bounded_succ(found), rx)
        addr = get(past, V(2428), inside)
        less = H(flip(eqb), at(D.gt, j))
        return pair(K, give(-W.expr[-fits(k)][2], j, less, pack(small, eqb, db, addr)))
    premise = IF(LT(O, B), Bex(j, suc(B), EQ(add(O, j), B)))
    fitted = get(use(fact(premise, line('pa', 4, O, B, j)), large), j, got)
    lower = use(at(maximal, k), fitted)
    out = left(flip(eq), le_le(lower, D.in_sum(h, h)))
    return gens([a, h], intro(maximal.f, out))


if __name__ == '__main__':
    init3(sys.argv[1])
    W.finish(theorem())
