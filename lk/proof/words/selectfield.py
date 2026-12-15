"""Hit [T,T^2] by extending a short sequence until it crosses T.
The outer ten squarings are a choice of writer parameter."""
from schedule import *
import schedule as SS

EXTRA = 10


def load_select(path, source='schedule'):
    global h, B, U, m, K, C, Z, O, two, cap, full, wide, empty, cb, four_, nine, pnine, p2, seed_, raise_, step_, a, target_, ta, lo, hi, pt, pa_, s, b, c
    SS.load_schedule(path, source)
    h, B, U, m, K, C, Z, O, two, cap = R0.h, R0.B, R0.U, R0.m, R0.K, R0.C, R0.Z, R0.O, R0.two, R0.cap
    full = SS.full
    if source == 'schedule':
        seed_, raise_, step_ = split(full, 3)
    four_, nine = sq(two), up(O)
    p2 = twice_pos(pa(6))
    pnine = at(D.zgt, cost(O))
    a, target_, s, b, c = vv(1700, 5)
    pa_ = hyp(LT(Z, a))
    lo = hyp(LE(two, target_))
    hi = hyp(LT(sq(target_), C))
    pt = lt_le(p2, lo)


def times9(x):
    return mul(nine, x)


def stretch(x):
    return D.factor(pnine, x)


def price(s, b):
    return OR(AND(EQ(s, two), EQ(b, O)), OR(AND(EQ(s, four_), EQ(b, nine)),
                                      AND(LE(nine, s), LE(b, times9(s)))))


def cost_lemma():
    eq = P.identity_eq(add(cost(b), b), times9(b))
    return gen(b, intro(LT(Z, b), right(eq, D.plus_l(cost(b), use(pa(7, b), hyp(LT(Z, b)))))))


def double_le(p, px, py):
    return le_le(D.times_r(p, px), D.times_l(py, p))


def price_laws():
    # 9 <= 16
    seven = A0.cost(O, 7)
    large = right(P.identity_eq(add(nine, seven), sq(four_)), D.in_sum(nine, seven))
    cstep = use(at(cost_lemma(), b), hyp(LT(Z, b)))
    goal = price(sq(s), up(b))
    branches = [AND(EQ(sq(s), two), EQ(up(b), O)), AND(EQ(sq(s), four_), EQ(up(b), nine)),
                    AND(LE(nine, sq(s)), LE(up(b), times9(sq(s))))]
    ps = hyp(LT(Z, s))

    def arm(idx, p):
        x, y = split(p)
        if idx == 0:
            small = right(flip(lift(x, times9)), le_le(use(pa(7, nine), pnine),
                         right(pa(12, two, nine), D.factor(p2, nine))))
            ok = left(flip(y), small)
            result = choose_or(branches, 1, pair(lift(x, sq), lift(y, up)))
        elif idx == 1:
            ok = left(flip(y), right(pa(12, s, nine), D.factor(ps, nine)))
            ge = right(flip(lift(x, sq)), large)
            z = left(flip(y), ge)
            result = choose_or(branches, 2, pair(ge, le_le(cstep, D.times_l(pnine, z))))
        else:
            ok = y
            ge = le_le(x, D.factor(ps, s))
            z = le_le(ok, D.times_r(x, ps))
            result = choose_or(branches, 2, pair(ge, le_le(cstep, D.times_l(pnine, z))))
        return pair(ok, result)
    res = either(hyp(price(s, b)), arm, n=3)
    return gens([s, b], intros([ps.f, LT(Z, b), price(s, b)], pack(cstep, *split(res))))


def healthy(s, b, c):
    return conj(LT(O, s), EQ(twice(c), s), LT(Z, b), price(s, b), reaches(s, b), LE(s, sq(target_)))


def active(i, s):
    return OR(LE(target_, s), LE(i, s))


def stage(i, L):
    return Bex(s, C, Bex(b, suc(L), Bex(c, s, AND(healthy(s, b, c), active(i, s)))))


def issue(i, L, x, y, z, lx, ly, lz, ok, hit):
    return intro_exists(stage(i, L), [(x, lx), (y, D.bounded_succ(ly)), (z, lz)], pair(ok, hit))


def preserve_or_extend(prior, i, L0, L1, room, price_step, first):
    # During the linear induction s<i+1 implies s<=i<=a. Later a
    # whole squaring of the target threshold costs at most one factor 9.
    j = suc(i) if first else sq(i)
    fits = pa(15, L0) if first else stretch(L0)

    def got(ls, lb, lc, info):
        ok, hit = split(info)
        big, half, pb, price_, reach_, small = split(ok, 6)
        ps = lt_trans(pa(6), big)
        bd = D.from_succ(b, L0, lb)

        def stay(g):
            return issue(j, L1, s, b, c, ls, le_le(bd, fits), lc, ok, g)

        def grow(st, limit, meets):
            cap = le_le(limit, room)
            limit_ = le_lt(pa(15, cost(b)), lt_le(at(D.gt, cost(b)), cap))
            smaller = double_le(weak_lt(st), ps, pt)
            child = le_lt(smaller, hi)
            found = apply(inst(at(step_, s, b), c, lc), big, child, half, limit_, reach_)
            newhalf = combine(flip(pa(14, s, c, c)), lift(half, lambda t: mul(s, t)))
            newbig = lt_trans(big, D0.sq_big(s, big)[0])
            p = pack(newbig, newhalf, at(D.zgt, cost(b)), nextprice, found, smaller)
            return issue(j, L1, sq(s), up(b), mul(s, c), child, limit, D.mul_l(ps, lc), p,
                         choose_or([LE(target_, sq(s)), LE(j, sq(s))], 1, meets))
        nine_, bound, nextprice = split(apply(at(price_step, s, b), ps, pb, price_), 3)

        def low(st):
            prev = cases(hit, absurd(st, hyp(LE(target_, s)), LE(i, s)), hyp(LE(i, s)))
            if first:
                def below(sj):
                    sa = le_le(D.from_succ(s, i, sj),
                                               weak_lt(use(at(D.pred, i, a), hyp(LT(suc(i), suc(a))))))
                    pricebound = le_le(nine_, D.times_l(pnine, le_le(bound, D.times_l(pnine, sa))))
                    ge = D.discard(s, sq(s), D0.sq_big(s, big)[0])
                    return grow(st, pricebound, le_le(D.add_r(prev, O), ge))
                return by_cases(LE(j, s), lambda enough: stay(choose_or([LE(target_, s), LE(j, s)], 1, enough)), below)
            return grow(st, le_le(nine_, D.times_l(pnine, bd)),
                        le_le(P.scale(i, prev),
                              D.times_r(prev, ps)))
        return by_cases(LT(s, target_), low, lambda yes: stay(choose_or([LE(target_, s), LE(j, s)], 0, yes)))
    return wrap_ex(prior, [s, b, c], got)


def choose_size(extra):
    price_step = price_laws()
    i = V(1710)
    L = times9(times9(a))
    ladder = [L]
    for _ in range(extra):
        ladder.append(times9(ladder[-1]))
    room = [hyp(LE(ladder[-1], h))]
    for j in range(extra - 1, -1, -1):
        room.insert(0, le_le(stretch(ladder[j]), room[0]))

    def I(i):
        return IF(LT(i, suc(a)), stage(i, L))
    small = le_le(lo, D.factor(pt, target_))
    seed_ok = pack(at(D.gt, O), refl(two), pa(6),
             choose_or(list(W.expr[price(two, O)][1:]), 0, pair(refl(two), refl(O))), seed_, small)
    hit = choose_or([LE(target_, two), LE(Z, two)], 1, pa(5, two))
    old = issue(Z, L, two, O, O, R0.small, le_le(use(pa(7, a), pa_), le_le(stretch(a), stretch(times9(a)))),
                         at(D.gt, O), seed_ok, hit)
    start = intro(LT(Z, suc(a)), old)
    cond = hyp(LT(suc(i), suc(a)))
    prev = use(hyp(I(i)), lt_trans(use(at(D.pred, i, a), cond), at(D.gt, a)))
    next_ = preserve_or_extend(prev, i, L, L, room[0], price_step, True)
    result = inst(induction(i, I(i), start, intro(cond.f, next_)), a, at(D.gt, a))

    def one_more():
        v, l = vv(1711, 2)
        cur = hyp(stage(v, l))
        amt = hyp(LE(times9(l), h))
        return gens([v, l], intros([cur.f, amt.f], preserve_or_extend(cur, v, l, times9(l), amt, price_step, False)))
    rule = one_more()
    n = a
    for j in range(extra):
        result = apply(at(rule, n, ladder[j]), result, room[j + 1])
        n = sq(n)
    upper = hyp(LE(target_, n))
    goal = Bex(s, C, conj(LT(O, s), LE(target_, s), LE(s, sq(target_)), marked(s)))

    def complete(ls, lb, lc, info):
        health, hit = split(info)
        big, _, _, _, ready, small = split(health, 6)
        reach = apply(at(raise_, s, b, h), ready, le_le(D.from_succ(b, ladder[-1], lb), room[-1]))
        meets = cases(hit, hyp(LE(target_, s)), le_le(upper, hyp(LE(n, s))))
        return give(goal, s, ls, pack(big, meets, small, reach))
    return gens([a, target_], intros([pa_.f, lo.f, hi.f, upper.f, room[-1].f], wrap_ex(result, [s, b, c], complete)))


if __name__ == '__main__':
    load_select(sys.argv[1])
    W.finish(finish_frame(choose_size(EXTRA)))
