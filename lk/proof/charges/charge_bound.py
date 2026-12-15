"""Pay all forty terms. The common per-term bound is at q^50 and the total is at q^48."""
from walk_charge import *
from large_normal import setup_normal
from raised import growth_le


def prove():
    q, x, w, s, e, F, f, *others = args = vv(2575, 17)
    hs = required(q, x, w, s, e, F, f, others)
    low, length, precision, small, den, fee, *given = map(hyp, hs)
    sys.setrecursionlimit(50000)
    n = row(x)
    c = mul(w, s)
    square = mul(c, c)
    d = epsilon(x, w, e)
    p = lambda k: power(q, k)
    goal = mul(F, square)
    two = twice(W.O)
    price, bill, taxes = charge_terms(q, x, w, s, e, F, f, others)
    norm, adj, derive = setup_normal()

    def constant(k):
        return le_le(derive(num(k), num(12), pa(5, num(12 - k))), low)
    unit = adj(constant(1), W.O, q)
    positive = lt_le(pa(6), unit)
    double = adj(constant(2), two, q)

    @cache
    def inc(i, j):
        pr = pa(15, p(i))
        for k in range(i, j):
            pr = le_le(pr, adj(D.factor(positive, p(k)), p(k), p(k + 1)))
        return pr

    def two_times(v):
        return combine(distribute_right(W.O, W.O, v), P.both(Y.one_l(v), Y.one_l(v), add))
    # q^54 * d <= C. In particular d <= C even at zero word count.
    local = adj(plus_bounds(small, small), twice(e), num(4))
    avg = prod_bound(length, le_le(local, constant(4)))
    pay = adj(P.scale(mul(p(54), w), avg), mul(p(54), d), mul(w, p(63)))
    paid = le_le(pay, P.scale(w, le_le(inc(63, 64), precision)))
    relaxed = le_le(D.factor(lt_le(positive, inc(1, 54)), d), paid)
    large = growth_le(low, 1)
    cost0 = adj(plus_bounds(pa(15, mul(num(16), c)), P.scale(num(10), relaxed)),
              add(mul(num(4), mul(num(4), c)), mul(num(10), d)), mul(num(26), c))
    cost1 = le_le(derive(num(26), p(2), large, pa(5, num(118))), inc(2, 4))
    expr = le_le(cost0, adj(P.scale(c, cost1), mul(num(26), c), mul(p(4), c)))
    rate = p(50)
    first = le_le(adj(P.scale(mul(rate, mul(F, d)), expr), mul(rate, price), mul(mul(F, c), mul(p(54), d))),
                adj(P.scale(mul(F, c), paid), mul(mul(F, c), mul(p(54), d)), goal))
    print('center', W.total_lines, flush=True)
    # Large scalar coefficients enter the proof just once.
    limit = prod_bound(low, large)

    def coefficient(k):
        return le_le(adj(D.in_sum(num(k), num(1728 - k)), num(k), mul(num(12), mul(num(12), num(12)))), limit)
    weights = [coefficient(k) for k in (510, 512, 1024)]
    mixed = adj(P.scale(rate, P.scale(n, prod_bound(weights[2], pa(15, W.expr[bill[2]][2])))), mul(rate, mul(n, bill[2])),
              mul(mul(F, c), mul(p(53), mul(num(4), d))))
    cheaper = adj(P.scale(mul(p(53), d), constant(4)), mul(p(53), mul(num(4), d)), mul(p(54), d))
    mixed = le_le(mixed, adj(P.scale(mul(F, c), le_le(cheaper, paid)), D.data(mixed)[0], goal))
    print('mixed', W.total_lines, flush=True)
    # All four matrix lengths and all eight motion paths are <= q^10.
    smallx = le_le(short_rows(x), length)
    short = le_le(smallx, inc(8, 10))
    four = adj(prod_bound(constant(4), smallx), twice(twice(x)), p(9))
    sizes = [le_le(four, inc(9, 10)), short, short, le_le(length, inc(8, 10))]
    cut = mul(cell(c), f)
    small_cut = adj(P.scale(square, prod_bound(double, le_le(fee, double))), cut, mul(p(2), square))
    max_error = mul(p(24), square)

    def raise_bound(proof, i, j):
        return le_le(proof, adj(P.scale(square, inc(i, j)), mul(p(i), square), mul(p(j), square)))
    errs = [*given[:2], None, *[val for val in given[2:] for _ in range(2)]]
    prices = []
    for i, proof in enumerate(given[2:]):
        t = path(x, i)
        a = le_le(derive(t, n, pa(5, x), pa(5, num(4 - i // 2))), sizes[3]) if i < 4 else le_le(unit, inc(1, 10))
        err = D.data(proof)[1]
        term = mul(t, mul(n, twice(twice(err))))
        factor = prod_bound(a, prod_bound(length, prod_bound(constant(4), proof)))
        prices.append(adj(factor, term, mul(p(43), square)))
    for i, lim in enumerate(sizes):
        k = D.data(lim)[1]
        diag = adj(prod_bound(lim, small_cut), mul(k, cut), mul(p(12), square))
        full = adj(prod_bound(lim, diag), mul(k, mul(k, cut)), mul(p(22), square))
        pair0 = [raise_bound(full, 22, 24), raise_bound(diag, 12, 24)]
        errs.extend(pair0[::-1] if i == 3 else pair0)
        factor = prod_bound(lim, prod_bound(lim, prod_bound(length, prod_bound(double, small_cut))))
        term = mul(k, mul(k, mul(n, twice(cut))))
        prices.append(raise_bound(adj(factor, term, mul(p(31), square)), 31, 43))

    def deliver(term, estimate, k):
        scaled = adj(P.scale(rate, estimate), mul(rate, term), mul(p(50 + k), square))
        more = le_le(inc(50 + k, 96), den)
        return le_le(scaled, adj(P.scale(square, more), mul(p(50 + k), square), goal))
    print('estimates', W.total_lines, flush=True)
    rates = [1] * 8 + [4, 2, 2, 10]
    weights.extend(le_le(constant(k), inc(1, 3)) for k in rates for _ in range(2))
    bills = []
    for i, (term, err, weight) in enumerate(zip(bill, errs, weights)):
        if i == 2:
            bills.append(mixed)
            continue
        raw = prod_bound(length, prod_bound(weight, left(two_times(D.data(err)[1]), prod_bound(double, err))))
        bills.append(deliver(mul(n, term), raw, 36))
    prices = [deliver(t, prod_bound(constant(k), l), 44) for k, t, l in zip(rates, taxes, prices)]
    # One addition proof per item. Keep the actual S210 nesting of the bill intact.
    def gather(terms, proofs, inside):
        # Distribute only the external factors, keeping the summands opaque.
        result = right(flip(Y.one_l(goal)), proofs[0])
        t = terms[0]
        for j, (r, h) in enumerate(zip(terms[1:], proofs[1:]), 1):
            summed = plus_bounds(result, h)
            c0 = W.O if j == 1 else num(j)
            combine0 = combine(lift(flip(Y.one_l(goal)), lambda v: add(mul(c0, goal), v)),
                             flip(distribute_right(c0, W.O, goal)))
            if j == 1:
                combine0 = trans(combine0, lift(norm(two, num(2)), lambda t: mul(t, goal)))
            if inside:
                join = combine(flip(pa(14, rate, mul(n, t), mul(n, r))), lift(flip(pa(14, n, t, r)), lambda u: mul(rate, u)))
            else:
                join = flip(pa(14, rate, t, r))
            result = left(join, right(combine0, summed))
            t = add(t, r)
        return result
    all_bill = gather(bill, bills, True)
    all_tax = gather(taxes, prices, False)
    whole = budget(q, x, w, s, e, F, f, others)
    both = plus_bounds(plus_bounds(first, all_bill), all_tax)
    bound = setup_normal([price, total(bill), total(taxes), rate, goal, n])[1](both, mul(rate, whole), mul(num(40), goal))
    final = le_le(bound, adj(P.scale(goal, derive(num(40), p(2), large, pa(5, num(104)))), mul(num(40), goal), mul(p(2), goal)))
    paid0 = cancel_times(lt_le(positive, inc(1, 2)), left(combine(lift(norm(rate, mul(p(2), p(48))), lambda v: mul(v, whole)), pa(11, p(2), p(48), whole)), final))
    return gens(args, intros(hs, pair(paid, paid0)))


if __name__ == '__main__':
    run(prove)
