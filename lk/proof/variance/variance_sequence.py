"""Consecutive periods are the fourth powers of d and 2d. There is no change of code between steps."""
from decay_data import *
from walk_charge import charge_terms


def fourth(d):
    return rep(d, 2)


def period_equality(d):
    return setup_normal()[0](mul(num(16), fourth(d)), fourth(twice(d)))


def first_time(walk):
    low = arithmetic_facts(walk)[1]
    fits = setup_normal()[2](twice(W.O), walk.q, low, pa(5, num(10)))
    two = le_le(fits, grow_le(walk.positive(), 13))
    one = le_le(D.in_sum(W.O, W.O), two)
    allowed = left(flip(period_equality(W.O)), growth_le(two, 2))
    return law(walk.paid, W.O, under(one), Y.dy_one(), allowed)


def change_syntax(walk, raw, x, y, r, s):
    scalar, bill0, taxes = charge_terms(*charge_args(walk))
    a = add(scalar, mul(walk.n, total(bill0)))
    b = total(taxes)
    goal = contraction(rate(), walk.E, x, y, r, s)
    lhs, rhs = W.expr[-goal][2:0:-1]
    return setup_normal([a, b])[1](raw, lhs, rhs)


def prove():
    walk = Walk(family_vars())
    d = V(1354)
    t = V(1352)
    x, y, r, s = vs = vv(1350, 4)
    idx = ran(vs, suc(walk.size))
    ld = hyp(LT(d, suc(walk.end)))
    dd = hyp(dy(d))
    upper = hyp(LE(twice(d), walk.end))
    period = fourth(d)
    current = inst(walk.variance, period, under(growth_le(last_le(ld), 2)))

    def side(sign):
        proof = split(current, 4)[sign]
        target = Bex(t, suc(walk.size), walk.score(d, sign, t))
        return get(proof, t, lambda lt, root: give(target, t, lt, root))
    match = period_equality(d)
    room = left(flip(match), growth_le(upper, 2))
    new = proj(law(walk.paid, d, ld, dd, room), 1)
    data = [*walk.column(d, x, y), *walk.column(twice(d), r, s)]
    inputs = list(map(hyp, data))
    for j in range(2):
        def read(p):
            return walk.V(p, j, walk.n, W.Z, vs[2 + j])
        inputs[2 + j] = rw(flip(match), read, inputs[2 + j])
    old = apply(many(new, *slots0(idx)), *inputs)
    result = change_syntax(walk, old, *vs)
    step = intro_all(idx, intros(data, result))
    whole = pair(pair(side(0), side(1)), intro(upper.f, step))
    schedule0 = intro_all([(d, suc(walk.end))], intro(dd.f, whole))
    cost = proj(first_time(walk), 0)
    distinguish(cost.f, bill(walk))
    return gens(walk.vs, intros(walk.hs(), pair(cost, schedule0)))


if __name__ == '__main__':
    run(prove)
