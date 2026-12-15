"""One Nisan-Wigderson discrepancy bound, with two guesses per direction."""
from anchor import *
import parity as Y, sys
from row import many


def truthproof(predicate, evidence):
    # Evaluate a Boolean formula from specified literals.
    if predicate in evidence:
        return True, evidence[predicate]
    if -predicate in evidence:
        return False, evidence[-predicate]
    op, x, y = W.expr[abs(predicate)]
    assert op == '|'
    l, p = truthproof(x, evidence)
    r, q = truthproof(y, evidence)
    if l:
        pr = Fact(abs(predicate), p.ctx, line('or', line('w', p.n, y), x, y))
    elif r:
        pr = Fact(abs(predicate), q.ctx, line('or', line('w', q.n, x), x, y))
    else:
        pr = pair(p, q)
    return (pr.f == predicate), pr


def definitions(u, v):
    a, b, h = [tagged(i, u, v) for i in [55, 56, 57]]
    test = OR(AND(-h, a), AND(h, b))
    return [a, b, test, *[Y.iff(tagged(i, u, v), h) for i in range(58, 62)]]


def build():
    q, r, d, x, t = vs(1850, 5)
    N = mul(r, q)
    S.limits.update({x: r, t: q})
    home = Actual({str(i): (lambda u, v, i=i: definitions(u, v)[i]) for i in range(7)})
    home.binder = lambda tab: 41 if tab.name.endswith('in') else 7
    a, b, test, *flags = [atom(str(i), 2)(x, t) for i in range(7)]
    weights = [a, b, test, *[s + s for s in flags]]
    blocks = [Scan(str(i) + 'in', t, [x], w) for i, w in enumerate(weights)]
    totals = [Scan(str(i) + 'out', x, [], block()) for i, block in enumerate(blocks)]
    bits = definitions(x, t)
    four = []
    for j, g in enumerate([-bits[0], bits[1], bits[0], -bits[1]]):
        pred = tagged(58 + j, x, t)
        mirror = Y.iff(pred, g)
        four.append((pred, assume("guess", Ball(x, r, Ball(t, q, mirror)))))
    no = []
    for scan in totals[3:]:
        v = V(582)
        cost = add(mul(d, N), twice(N))
        g = scan.table.graph([r], v)
        no.append(assume('no prediction', -A(v, chain(LT(v, home.B), g, LE(cost, mul(d, v))))))

    def counts(xs, forward):
        a, b, u, j, k, l, m = xs
        yin = a + b
        yout = u + u
        if forward:
            return j + k, yin, yout
        return l + m, yout, yin

    def identity(forward):
        score, left0, right0 = counts(weights, forward)
        form0 = eq(score + (left0 + left0), num(twice(W.O)) + (right0 + right0))

        def evaluate(e):
            def split_cases(prev):
                if len(prev) < 3:
                    item = tagged(55 + len(prev), x, t)

                    def branch(p):
                        return split_cases([*prev, p])
                    return by_cases(item, branch, branch)
                env = {p.f: p for p in prev}
                for pred, rule in four:
                    first, second = split(many(rule, (x, e.bound(x, r)), (t, e.bound(t, q))))
                    want = -W.expr[second.f][1]
                    if want in env:
                        env[pred] = use(second, env[want])
                    else:
                        env[-pred] = prove_by_contra(pred, use(first, hyp(pred)), env[-want])
                facts = {}
                for obj, formula in zip([a, b, test, *flags], bits):
                    _, pv = truthproof(formula, env)
                    facts[obj] = value(e, obj, pv)

                def reduce(t):
                    if t.op == 'n':
                        return refl(e(t))
                    if t.op == 'at':
                        return facts[t]
                    return eqop(*map(reduce, t.parts), add)
                l, r0 = map(reduce, form0[1:])
                return combine(l, P.identity_eq(D.data(l)[1], D.data(r0)[1]), flip(r0))
            return split_cases([])
        unit = prove([x, t], form0, evaluate)
        section = integrate(unit, t, blocks)
        return integrate(section, x, totals)

    def lacks(e, j):
        scan = totals[3 + j]
        v = V(1860)
        target = scan()

        def bad(info):
            lv, data, low = split(info, 3)
            eq0 = flip_table(scan.table, [r], v, e(target), (lv, data), e.proof(target))
            return weak_lt(rw(eq0, lambda w: LT(mul(d, w), add(mul(d, N), twice(N))), low))
        return unpack(no[j], v, bad)

    def result(forward):
        price, lo, hi = counts([scan() for scan in totals], forward)
        law = identity(forward)
        out = le(num(d) * hi, num(d) * lo + num(twice(N)))

        def prove_bound(e):
            j = 0 if forward else 2
            debit = plus_bounds(lacks(e, j), lacks(e, j + 1))
            proof = law.use(e)
            pv, lv, hv = e(price), e(lo), e(hi)
            raw = plus_bounds(debit, pa(15, mul(d, twice(lv))))
            eq0 = as_eq(proof, add(pv, twice(lv)), add(twice(N), twice(hv)))
            raw = left(lift(eq0, lambda z: mul(d, z)),
                     P.adjust(raw, mul(d, add(pv, twice(lv))), add(add(mul(d, twice(N)), twice(twice(N))), mul(d, twice(lv)))))
            lhs = mul(d, hv)
            rhs = add(mul(d, lv), twice(N))
            pr = P.cancel(raw, twice(lhs), twice(rhs), mul(d, twice(N)))
            rev = hyp(LT(rhs, lhs))
            return prove_by_contra(rev.f, twice_lt(rev), pr)
        return prove([], out, prove_bound).pr
    return close([q, r, d], pair(result(True), result(False)))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(build())
