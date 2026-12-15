"""Insert the masked decoder at the two simultaneous design witnesses."""
from realpanel import *
import tight, price as PR, ranks, span
from span import up


def solve():
    configure()
    ranks.Z, ranks.O = W.Z, W.O
    x, p, y, J = vv(2410, 4)
    q = suc(p)
    N = mul(up(q, 5), q)
    a = V(2420)
    args = [*A.pars, x, p, a]
    hs, base = guards_of(at(reuse.copy('bothdesigns'), *args))
    *first, big, house, pq, dq, top, xq, apos, aq = map(hyp, hs)
    assert len(first) == 4
    h, B, U, m = A.pars
    n = PR.rows(J)
    mult = PR.rep(W.O, 20)
    early, late = PR.alphabet(mult), PR.alphabet(J)
    code = V(2310)
    panel = reuse.copy('realpanel')

    def space(size, ph, major):
        tight.C.m = up(size, 6)
        phys, frame, req = tight.space(h, size, [B, U, m])
        _, b, _, limit, u, r = phys
        ready = [proj(frame[0], 1), proj(frame[1], 0), proj(frame[2], 1), proj(frame[3], 0)]

        def clear(pr):
            return cut(major, cut(ph, pr))
        conditions = list(map(clear, ready))
        # The virtual radix is smaller than the physical one.
        over = proj(proj(frame[3], 1), 1)
        hpos = ph
        for _ in range(17):
            hpos = span.pos2(hpos)
        bound = le_lt(D.factor(hpos, limit), clear(over))
        return [h, b, u, r], conditions, weak_lt(bound)

    def take(ly, lJ, data):
        dy, seq0, jp, jx, nx, ny, d0, d1 = split(data, 8)
        jh = le_le(jx, house)
        ph = lt_le(jp, jh)
        qh = le_le(top, PR.powerbound(house, 11))
        pre = space(h, ph, PR.climb(ph, 11))
        post = space(q, ph, qh)

        def positive(p0):
            t = twice_pos(p0)
            z = D.data(t)[1]
            return lt_le(t, D.in_sum(z, twice(z)))
        a0 = pa(6)
        for _ in range(20):
            a0 = twice_pos(a0)
        firstq = positive(a0)
        secondq = positive(jp)
        pn = L0(pa(9, late), D.mul_l(secondq, jp))

        def block(lw, tr):
            def supply(n, Q, base, pn, pQ, space0, original, extra):
                ar, facts, fit = space0
                word, amount = vv(2182, 2)
                labels, available = split(original)
                limit = suc(up(base, 8))
                coarse = BB.params[4:-1]

                def offered(lword, ltotal, valid):
                    budget, layout = split(valid)
                    paid = proj(budget, 1)
                    if extra is not None:
                        paid = le_le(paid, extra)
                    claim = at(panel, *ar, n, Q, J, word, limit, amount, N, *coarse, G.current, up(base, 2), code)
                    gs, out = guards_of(claim)
                    covered = [*facts, jh, lword, fit, ltotal, layout]
                    for slot, pr in enumerate([*covered, *([None] * 11), None, pn, pQ]):
                        if pr is None:
                            continue
                        assert pr.f == gs[slot], (slot, show(pr.f, 6), show(gs[slot], 6))
                        out = cut(pr, out)
                    upper = D.data(paid)[0]
                    target = mul(BB.length, BB.H)
                    full = hyp(LE(upper, target))
                    bound = le_le(paid, full)
                    assert bound.f == gs[20]
                    out = cut(bound, out)
                    cert = gens([*coarse, G.current], intros([*gs[9:20], full.f], out))
                    result = pack(budget, layout, cert)
                    return intro_exists(Bex(word, mul(ar[1], ar[2]), Bex(amount, limit, result.f)),
                                   [(word, lword), (amount, ltotal)], result)
                return pair(labels, wrap_ex(available, [word, amount], offered))
            first = supply(n, early, h, pn, firstq, pre, d0, ny)
            second = supply(a, late, q, apos, secondq, post, d1, None)
            contents = pack(tr, first, second)
            return give(Bex(code, D.data(lw)[1], contents.f), code, lw, contents)
        data0 = pack(dy, jp, jx, nx, ny, get(seq0, code, block))
        return intro_exists(Bex(y, suc(x), Bex(J, suc(x), data0.f)), [(y, ly), (J, lJ)], data0)
    return gens(args, intros(hs, wrap_ex(base, [y, J], take)))
L0 = D.L


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(solve())
