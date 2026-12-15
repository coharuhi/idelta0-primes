"""One greedy multiplier for all differences and arbitrary input weights."""
import collisions
from anchor import *
from locate import guards_of


def build():
    n, B, T, i, s, k = vs(1960, 6)
    v, u = vs(1974, 2)
    home = Actual({'bad': lambda i, s: collisions.bad(n, B, suc(i), s)}, {'weights': T})
    home.binder = lambda tab: 8 if tab.name == 'events' else tab.tag + 10
    S.limits.update({i: n, s: B, k: suc(B)})
    wt = atom('weights', 1)
    meet = atom('bad', 2)
    mass = Scan('base', i, [], wt(i))
    loss = wt(i) * meet(i, s)
    events = Scan('events', s, [i], meet(i, s))
    first = Scan('charge', i, [s], loss)
    second = Scan('columns', s, [], first())
    inner = Scan('bydelta', s, [i], loss)
    outer = Scan('sum', i, [], inner())
    rect = Scan('rectangle', i, [k], inner(k))
    exchange = switch([], i, s, first, second, inner, outer, rect, k)
    pn = assume('positive', LT(W.Z, n))
    big = assume('range', LE(twice(n), B))
    pB = lt_le(twice_pos(pn), big)
    credit = add(twice(n), n)
    phys = [home.real, home.big, home.H, home.B, home.U, home.m]
    rule = at(reuse.copy('collisions'), *phys, n, B, suc(i))
    hs, out = guards_of(rule)
    assert len(hs) == 10
    for j, f in enumerate(hs):
        if j == 7:
            q = at(D.zgt, i)
        elif j == 8:
            q = D.discard(i, n, hyp(LT(i, n)))
        elif j == 9:
            q = big
        else:
            assert f in S.conditions
            q = hyp(f)
        out = cut(q, out)

    def row(e):
        v = e(events())
        a, b = e.proof(events())
        bound = use(inst(out, v, a), b)
        return le_le(bound, D.plus_l(twice(n), D.discard(i, n, e.bound(i, n))))
    count = prove([i], le(events(), credit), row)
    fixed = integrate(prove([i, s], eq(loss, meet(i, s) * wt(i)),
                   lambda e: pa(12, e(wt(i)), e(meet(i, s)))), s, [inner, events])

    def weighted(e):
        eq0 = as_eq(fixed.use(e), e(inner()), mul(e(wt(i)), e(events())))
        return left(flip(eq0), P.scale(e(wt(i)), count.use(e)))
    groups = integrate(prove([i], le(inner(), wt(i) * num(credit)), weighted), i, [outer, mass])
    # Assume that every multiplier is too expensive. Sum the resulting
    # strict inequalities, retaining the nonzero integer slack.
    base = mass.table.graph([n], v)
    found = Bex(s, B, Bex(u, home.B, AND(first.table.graph([s, n], u), LE(mul(B, u), mul(credit, v)))))

    def step(e):
        a, b = e.proof(mass())
        align = flip_table(mass.table, [n], e(mass()), v, (a, b), (hyp(LT(v, home.B)), hyp(base)))
        ask = LE(mul(B, e(first())), mul(credit, v))
        lv, g = e.proof(first())
        success = intro_exists(found, [(s, e.bound(s, B)), (e(first()), lv)], pair(g, hyp(ask)))
        denied = prove_by_contra(ask, success, hyp(-found))
        extra = D.discard(mul(credit, v), mul(B, e(first())), denied)
        return left(lift(flip(align), lambda t: suc(mul(credit, t))), extra)
    lower = integrate(prove([s], le(num(credit) * mass() + num(W.O), num(B) * first()), step), s, [second])

    def finish(e):
        total = left(exchange.use(e), groups.use(e))
        top = P.adjust(total, e(second()), mul(credit, e(mass())))
        x = mul(credit, e(mass()))
        floor = P.adjust(lower.use(e), mul(B, suc(x)), mul(B, e(second())))
        false = cancel_times(pB, le_le(floor, P.scale(B, top)))
        return prove_by_contra(-found, at(D.gt, x), false)
    result = prove([], found, finish).pr
    return close([n, B, T], intro_all([(v, home.B)], intro(base, result)))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(build())
