"""Supply the arithmetic data before asking for a single oracle tree.

The S175 choice of sizes and both placement witnesses is reproduced here.
The final block keeps all 52 guards in order. This lets a new test depend on
these very witnesses without letting the witnesses depend on that test.
"""
from source175 import *
from raised import grow_le as climb, growth_le as powerbound
from span import pos2, sq_strict


def space_for(h, q, frame):
    b, u, m = frame
    base = rank_frame(h, b, u, m)
    facts = list(map(hyp, base))
    ph = hyp(LT(W.Z, h))
    small = hyp(LE(q, rep(h, 11)))
    hB = lt_trans(facts[0], D.H(flip(facts[1]), at(D.gt, m)))
    upper, rb = ph, proj(facts[2], 0)
    steps = []
    square = previous('square')
    for j in range(20):
        if j == 19:
            small = powerbound(small, 8)
            lim = le_lt(small, hB)
            size = rep(q, 8)
            virtual = D.discard(size, b, lim)
            tall = le_lt(le_le(steps[17], steps[18]), hB)
            room = lt_le(D.mul_lt(tall, at(D.zgt, size)), D.times_l(rb, virtual))
        else:
            steps.append(D.factor(upper, D.data(upper)[1]))
            hB = sq_strict(hB, upper, rb)
            upper, rb = pos2(upper), pos2(rb)
        facts = split(law(square, h, b, u, m, *facts), 4)
        m = add(mul(b, m), m)
        b, u = mul(b, b), mul(u, u)
    return [h, b, u, m], list(facts), suc(size), room


def prove():
    a0 = V(2430)
    a = add(a0, extra())
    t = V(1800)
    frame = vv(1200, 5)
    h, B, U, m, c = frame
    p = V(1762)
    q = suc(p)
    x = twice(t)
    d = rep(x, 8)
    high = pa(15, d)
    n = V(2731)
    H0, addr, L0, w = vv(2712, 4)
    pred = V(3)
    y, J, code, current = map(V, [2412, 2413, 2310, 2640])
    word, amount = vv(2182, 2)
    M, L = V(3852), V(401)
    src = previous('reserve')
    layout0 = previous('install')
    designs = at(layout0, *frame[:4], a0, t, p)

    def space(size, ph, major):
        ar, ready, limit, over = space_for(h, size, [B, U, m])

        def clear(pr):
            return cut(major, cut(ph, pr))
        hpos = ph
        for _ in range(17):
            hpos = pos2(hpos)
        bound = le_lt(D.factor(hpos, limit), clear(over))
        return ar, list(map(clear, ready)), weak_lt(bound)

    def enter(pr, f):
        t = W.expr[pr.f][1]

        def inside(g):
            out = f(g)
            return choose(E(t, out.f), t, out)
        return unpack(pr, t, inside)

    def bounded(pr, f):
        return enter(pr, lambda z: pair(proj(z, 0), f(proj(z, 1))))

    def sized(g):
        fit, maximal, storage = split(g, 3)

        def fill(g):
            info, rest = split(g)
            *frm, credit, limit = split(info, 9)
            bound = pa(15, x)
            nine = W.O
            for _ in range(8):
                nine = suc(nine)
            for _ in range(12):
                bound = le_le(bound, D.factor(at(D.zgt, W.expr[nine][1]), D.data(bound)[0]))
            xh = le_le(bound, credit)

            def field(summary):
                *rules, estimate = split(summary, 9)
                small, lo, hi, _, dy, law, *etc = rules
                bigq = proj(law, 0)
                data = apply(designs, *frm[:4], fit, maximal, xh, bigq, dy, lo, hi)
                px = twice_pos(proj(proj(fit, 0), 0))
                low = px
                for _ in range(8):
                    low = pos2(low)
                facts = apply(at(estimate, d), low, high)
                precision = mul(d, d)
                pq = proj(dy, 0)
                cq = le_le(D.factor(pos2(low), precision), lo)
                price = le_le(cq, climb(pq, 7))

                def got(g):
                    cert, huge, cheap, passes = split(g, 4)
                    proof = split(cert, 17)
                    cover, paid = proof[11:13]
                    pos = hyp(LT(W.Z, n))
                    reach = hyp(LE(twice(n), mul(L0, H0)))
                    sizes = apply(at(passes, n), pos, reach)

                    def chosen(g):
                        dy0, jp, jx, nx, ny, found = split(g, 6)
                        jh = le_le(jx, xh)
                        ph = lt_le(jp, jh)
                        qh = le_le(hi, powerbound(xh, 11))
                        pre = space(h, ph, climb(ph, 11))
                        post = space(q, ph, qh)

                        def positive(p0):
                            t0 = twice_pos(p0)
                            z = D.data(t0)[1]
                            return lt_le(t0, D.in_sum(z, twice(z)))
                        pm = pa(6)
                        for _ in range(20):
                            pm = twice_pos(pm)
                        firstq, secondq = positive(pm), positive(jp)
                        pn = D.L(pa(9, six(J)), D.mul_l(secondq, jp))

                        def block(lcode, g):
                            tr, left0, right0 = split(g, 3)

                            ar, framewide, limit = pre
                            limit2 = post[2]
                            sw, sa = vv(2184, 2)
                            early = proj(left0, 1)
                            later = proj(right0, 1)
                            bound0 = le_le(nx, cover)
                            above = le_le(bound0, cheap)
                            high0 = lt_le(add_pos_left(n, pos), le_le(reach, cheap))
                            bound1 = le_le(D.in_sum(n, n), reach)
                            mm = mul(rep(q, 5), q)
                            small1 = prod_bound(pa(15, rep(q, 5)), climb(pq, 5))
                            pm = pq
                            for _ in range(6):
                                pm = pos2(pm)
                            boundM = le_le(small1, climb(pm, 2))
                            bigM = lt_le(D.bounded_succ(boundM), limit2)
                            ll = mul(six(doubled(W.O, 20)), J)
                            slack = add(d, twice(ll))
                            a1, b1 = vv(2440, 2)
                            numeric = gen(a1, gen(b1, P.identity_eq(add(twice(mul(a1, a1)), mul(mul(b1, a1), twice(twice(W.O)))),
                                                        mul(a1, twice(add(a1, twice(b1)))))))
                            cost = same_le(at(numeric, d, ll))

                            def take(lword, lamt, results):
                                budget, layout, out = split(results, 3)
                                within = le_le(proj(budget, 1), le_le(ny, cover))

                                def take2(lsw, lsa, data2):
                                    budget2, layout2, _ = split(data2, 3)
                                    within2 = le_le(proj(budget2, 1), reach)
                                    fields = [a, t, *frame, M, L, p, d, J, code, sw, sa, H0, alphabet(t), addr, pred, w, L0, t, precision, n, slack, word, amount]
                                    guards = [*frm[:4], ph, dy, qh, jh, jp, price, lcode, tr, lword, *proof[:11], bound0, above,
                                            facts, *framewide, limit, lamt, layout, within, pn, firstq, huge, paid, low, cost, high0,
                                            bigM, pos, secondq, lsw, bound1, limit2, lsa, layout2, within2]
                                    assert len(guards) == 51
                                    assert fields == inputs175()
                                    result = pack(*guards, refl(precision))
                                    for pr in frm[:4]:
                                        result = cut(pr, result)
                                    done = pack(budget2, layout2, result)
                                    bound = Bex(sw, mul(ar[1], ar[2]), Bex(sa, suc(rep(q, 8)), done.f))
                                    return intro_exists(bound, [(sw, lsw), (sa, lsa)], done)
                                done = pack(budget, layout, wrap_ex(later, [sw, sa], take2))
                                bound = Bex(word, mul(ar[1], ar[2]), Bex(amount, suc(rep(h, 8)), done.f))
                                return intro_exists(bound, [(word, lword), (amount, lamt)], done)
                            result = pack(tr, wrap_ex(early, [word, amount], take))
                            return give(Bex(code, mul(ar[1], ar[2]), result.f), code, lcode, result)
                        return pack(dy0, jp, jx, nx, ny, get(found, code, block))
                    real = gen(n, intros([pos.f, reach.f], bounded(sizes, lambda g: bounded(g, chosen))))
                    return pack(cert, huge, cheap, real)

                def next0(g, k=5):
                    if not k:
                        return got(g)
                    return bounded(g, lambda z: next0(z, k - 1))
                return pack(*rules, estimate, next0(data))

            def address(g):
                *layout, choice = split(g, 6)
                return pack(*layout, bounded(choice, field))
            return pair(info, bounded(rest, lambda g: bounded(g, address)))

        def within(g, k=5):
            if not k:
                return fill(g)
            return enter(g, lambda z: within(z, k - 1))
        return pack(fit, maximal, within(storage))
    out = bounded(at(src, mul(twice(W.O), a)), sized)
    return gen(a0, out)


if __name__ == '__main__':
    run(prove)
