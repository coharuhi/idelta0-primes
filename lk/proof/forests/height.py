"""Dyadic induction of depth at most (J+14)q using rank descent. No logarithm or enumeration of all leaves."""
from parameters import *


def floor_size(q):
    return mul(square(q), power(q, 12))


def depth(q, J):
    return mul(add(num(14), J), q)


def base_laws(q, m, J, Q):
    x = V(1145)
    return [LT(J, m), EQ(q, suc(m)), smooth.dy(q), rank(q, m, J, Q), Ball(x, suc(Q), IF(rank(q, m, W.Z, x), EQ(x, W.O)))]


def property0(t, c):
    return R(sums.address(178, [t]), c)


def prove():
    q, m, J, Q, x, t, c, u, r, i, v, w, j, y = vv(1141, 14)
    Z, O = W.Z, W.O
    eq, adj, derive = setup_normal()
    hs = base_laws(q, m, J, Q)
    lj, base, dy, top, zero = map(hyp, hs)
    init = hyp(property0(O, Z))
    step = hyp(W.All([t, c], chain(smooth.dy(t), property0(t, c), property0(twice(t), suc(c)))))

    def seen(t, r):
        return Bex(c, suc(r), property0(t, c))

    def good(u, r):
        return Ball(t, suc(u), IF(smooth.dy(t), seen(t, r)))

    def wrap(u, p):
        return intro_all([(t, suc(u))], intro(smooth.dy(t), p))
    dt = hyp(smooth.dy(t))
    pt = proj(dt, 0)
    # Start with width 1.
    e = D.anti(D.from_succ(t, O, hyp(LT(t, suc(O)))), use(pa(7, t), pt))
    start = wrap(O, give(seen(t, Z), Z, at(D.gt, Z), rw(flip(e), lambda a: property0(a, Z), init)))
    # Enlarge a width bound u to i*u, spending at most i steps.
    reach = hyp(good(u, r))

    def current(i):
        return good(mul(i, u), add(r, i))
    lz = hyp(LT(t, suc(mul(Z, u))))
    impossible = right(combine(pa(12, Z, u), pa(9, u)), D.from_succ(t, mul(Z, u), lz))
    begin = wrap(mul(Z, u), absurd(pt, impossible, seen(t, add(r, Z))))
    past = hyp(current(i))
    limit = mul(suc(i), u)
    lt = hyp(LT(t, suc(limit)))
    ltt = D.from_succ(t, limit, lt)
    budget = add(r, suc(i))

    def small(le):
        prev = use(inst(reach, t, D.bounded_succ(le)), dt)
        return get(prev, v, lambda lv, p: give(seen(t, budget), v, lt_le(lv, D.add_r(D.in_sum(r, suc(i)), O)), p))

    def large(gt):
        def no(eq0):
            bad = right(eq(mul(suc(Z), u), u), right(lift(flip(eq0), lambda k: mul(suc(k), u)), ltt))
            return absurd(gt, bad, seen(t, budget))

        def yes(pi):
            tu = mul(i, u)
            high = derive(t, twice(tu), ltt, D.factor(pi, u))
            # t>u and t <= (i+1)u force u>0.
            neg = hyp(EQ(Z, u))
            bad = right(pa(9, suc(i)), right(lift(flip(neg), lambda a: mul(suc(i), a)), ltt))
            pos = caseZero(u, lambda eq0: absurd(pt, cut(eq0, bad), LT(Z, u)), lambda p: p)
            split0 = smooth.is_even(dt, le_lt(use(pa(7, u), pos), gt))

            def half(lv, et):
                dv = use(at(smooth.dy_half(), v), rw(flip(et), smooth.dy, dt))
                le = smooth.halve_le(left(flip(et), high))
                old = use(inst(past, v, D.bounded_succ(le)), dv)

                def advance(lw, hit):
                    p = apply(at(step, v, w), dv, hit)
                    ln = H(lift(pa(2, r, i, O), suc), add_lt(lw, O))
                    return give(seen(t, budget), suc(w), ln, rw(et, lambda a: property0(a, suc(w)), p))
                return get(old, w, advance)
            return get(split0, v, half)
        return caseZero(i, no, yes)
    nxt = wrap(limit, by_cases(LT(u, t), large, small))
    grow = gens([u, r], intro(reach.f, at(induction(i, current(i), begin, nxt), q)))
    C = floor_size(q)
    anchor = start
    for a in range(14):
        old = power(q, a) if a else O
        nex = power(q, a + 1) if a < 13 else C
        big = use(at(grow, old, mul(num(a), q)), anchor) if a else use(at(grow, old, Z), anchor)
        cost = add(mul(num(a), q) if a else Z, q)
        big = rw(eq(mul(q, old), nex), lambda t: good(t, cost), big)
        anchor = rw(eq(cost, mul(num(a + 1), q)), lambda t: good(nex, t), big)
    print("blocks", W.proofs, flush=True)
    prev = apply(at(reuse.copy('rank_step'), J, q, m), lj, base, dy)

    def goal(j, x):
        return good(mul(C, x), depth(q, j))

    def inv(j):
        return IF(LE(j, J), every([(x, suc(Q))], [rank(q, m, j, x)], goal(j, x)))
    lx = hyp(LT(x, suc(Q)))
    e = use(inst(zero, x, lx), hyp(rank(q, m, Z, x)))
    anchor = rw(eq(mul(num(14), q), depth(q, Z)), lambda t: good(C, t), anchor)
    first = rw(flip(trans(lift(e, lambda a: mul(C, a)), pa(10, C))), lambda a: good(a, depth(q, Z)), anchor)
    begin = intro(LE(Z, J), intro_all([(x, suc(Q))], intro(rank(q, m, Z, x), first)))
    more = hyp(LE(suc(j), J))
    old = use(hyp(inv(j)), weak_lt(lt_le(at(D.gt, j), more)))
    source = hyp(rank(q, m, suc(j), x))
    earlier = apply(at(prev, j, x), le_lt(more, lj), source)

    def descend(ly, data):
        ey, ry = split(data)
        known = use(inst(old, y, lt_trans(ly, lx)), ry)
        new = use(at(grow, mul(C, y), depth(q, j)), known)
        price = add(depth(q, j), q)
        change = trans(eq(mul(q, mul(C, y)), mul(C, mul(q, y))), lift(ey, lambda t: mul(C, t)))
        new = rw(change, lambda t: good(t, price), new)
        return rw(eq(price, depth(q, suc(j))), lambda t: good(mul(C, x), t), new)
    step0 = intro(more.f, intro_all([(x, suc(Q))], intro(source.f, get(earlier, y, descend))))
    end = use(at(induction(j, inv(j), begin, step0), J), pa(15, J))
    return gens([q, m, J, Q], intros([*hs, init.f, step.f], use(inst(end, Q, at(D.gt, Q)), top)))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
