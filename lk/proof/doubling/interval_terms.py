"""Read the exact interval obligations from the S383 implication with the three slots installed."""
from forest_bounds import *
from sized import limit


def raw_antecedent():
    return -W.expr[statement('install_interval')][1]


def first_slots(fields):
    h, b, m, J, Q = fields
    q = radix(up(h))
    return [(h, suc(limit(b))), (m, rep(radix(h), 20)), (J, q), (Q, suc(b))]


def open_interval():
    fields = interval_fields()
    h, b, m, J, Q = fields
    q = radix(up(h))
    main = hyp(raw_antecedent())
    hs, test = body(at(main, b).f, [], 2)
    conditions, branch = body(test, first_slots(fields), 18)
    _, short, large = W.expr[branch]
    aux, d, g = V(977), V(976), V(1401)
    assert W.expr[large][:2] == ('E', aux)
    exists = W.expr[large][2]
    assert W.expr[exists][:2] == ('E', d)
    bound, price, money = parts(W.sub(W.expr[exists][2], d, power(q, 54)), 3)
    assert W.expr[money][:2] == ('E', g)
    cap, paid, remaining = parts(W.sub(W.expr[money][2], g, twice(W.O)), 3)
    return hs, conditions, short, large, exists, money, remaining


def replace_term(f, old, new):
    @cache
    def visit(a):
        if a < 0:
            return -visit(-a)
        if a == old:
            return new
        op, *terms = W.expr[a]
        if op == 'v':
            return a
        return W.syntax(op, *map(visit, terms))
    return visit(f)


def obligations(s):
    *_, remaining = open_interval()
    ctx = interval_context()
    q, m0, C, _, f = coords(ctx)
    r = ctx[4]
    target = replace_term(remaining, precision_scale(q), s)
    hs, claims = body(target, [(r, suc(mul(q, q)))], 3)
    return hs, parts(claims, 3)
