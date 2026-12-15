"""Supply each row with two predictor indices at the fitted capacity."""
from indices import *
import storeword as C0, tight, price as PR, span, supply


def instance():
    RP.configure()
    args = [*F.pars[:-1], *BB.params[4:-1], RP.G.current, RP.price, RP.seed]
    src = at(supply.hold('realpanel'), *args)
    hs, pr = guards_of(src)
    A0 = V(2815)
    big = hyp(LT(W.O, BB.u))
    credit = hyp(LE(up(BB.u, 3), A0))
    cur = hyp(LT(RP.G.current, BB.u))
    extra = vv(2816, 5)
    real = lemma(hyp(pr.f), credit, big, cur, extra)
    return gens([*args, A0], intros([pr.f, big.f, credit.f, cur.f], real))


def solve():
    # Declare the generic implication before instantiating the ambient variables.
    basics = instance()
    h, B, U, m = A.pars
    a0, t, H0, addr, L0, w = vv(2710, 6)
    p, n = vv(2730, 2)
    q = suc(p)
    x = twice(t)
    pred = V(3)
    b = C0.Pad.cap(t)
    a = add(a0, C0.Pad.extra())
    args = [h, B, U, m, a0, t, p]
    hs, available = guards_of(at(reuse.copy('costed'), *args))
    fit = hyp(hs[4])
    rowcredit = reuse.copy('rowcredit')
    base, max0, pre = B, U, m
    for _ in range(20):
        base, max0, pre = mul(base, base), mul(max0, max0), add(mul(base, pre), pre)
    y, J, code, current = map(V, [2412, 2413, 2310, 2640])

    def got(lm, lh, la, ll, lw, summary):
        data, passes = split(summary)
        proof = split(data, 17)
        cover, paid, ratio, rank, rate, minimum = proof[11:]
        bound = hyp(LE(twice(n), mul(L0, H0)))
        pos = hyp(LT(W.Z, n))
        el = D.from_succ(L0, t, ll)
        C0.O = W.O
        high = C0.high(minimum)
        for k in reversed(range(6, 64)):
            high = le_lt(D.in_sum(PR.rep(W.O, k), PR.rep(W.O, k)), high)
        other = V(2822)

        def compare(lp, ready):
            low, eq, *_ = split(ready, 4)
            same = combine(pa(3, W.O, other), flip(eq), proof[1], pa(3, pred, W.O))
            return H(cancel_left(same, other, pred), low)
        mt = get(proj(fit, 1), other, compare)
        huge, cheap, square = split(apply(at(rowcredit, H0, b, addr, pred, t, L0),
                                  *proof[:4], high, mt, el, ratio), 3)
        upper2 = le_le(le_le(D.in_sum(n, n), bound), cheap)
        sizes = apply(at(passes, n), pos, bound)

        def handle(pr, Q, base0, enough):
            labels, proof0 = split(pr)
            word, amount = vv(2182, 2)

            def take(lword, lamount, results):
                budget, layout, out = split(results, 3)
                rows = D.data(enough)[1]
                width = suc(up(base0, 8))
                M = mul(up(q, 5), q)
                args = [h, base, max0, pre, rows, Q, J, word, width, amount, M, H0, b, addr, pred, w, L0, t, current, up(base0, 2), code, a]
                r = hyp(LT(current, rows))
                claims = apply(at(basics, *args), at(out, current), huge, paid, lt_le(r, enough))
                result = pack(budget, layout, intro_all([(current, rows)], claims))
                target = Bex(word, mul(base, max0), Bex(amount, width, result.f))
                return intro_exists(target, [(word, lword), (amount, lamount)], result)
            return pair(labels, wrap_ex(proof0, [word, amount], take))

        def placed(ly, lj, choices):
            *rest, found = split(choices, 6)
            upper1 = le_le(rest[3], le_le(cover, cheap))

            def install(lcode, record):
                tr, left0, right0 = split(record, 3)
                early = handle(left0, PR.alphabet(PR.rep(W.O, 20)), h, upper1)
                later = handle(right0, PR.alphabet(J), q, upper2)
                content = pack(tr, early, later)
                return give(Bex(code, mul(base, max0), content.f), code, lcode, content)
            result = pack(*rest, get(found, code, install))
            return intro_exists(Bex(y, suc(x), Bex(J, suc(x), result.f)), [(y, ly), (J, lj)], result)
        real = gen(n, intros([pos.f, bound.f], wrap_ex(sizes, [y, J], placed)))
        value = pack(data, huge, cheap, real)
        target = value.f
        names = [pred, H0, addr, L0, w]
        bounds = [lm, lh, la, ll, lw]
        for v, l in reversed(list(zip(names, bounds))):
            target = Bex(v, D.data(l)[1], target)
        return intro_exists(target, list(zip(names, bounds)), value)
    out = wrap_ex(available, [pred, H0, addr, L0, w], got)
    return gens(args, intros(hs, out))


if __name__ == '__main__':
    init0(sys.argv[1])
    W.finish(solve())
