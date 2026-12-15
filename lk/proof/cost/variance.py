"""Second moment bound for a matrix with pairwise independent columns."""
from toolsum import *


def build():
    n, m, V0, W0, D0, i, j, k, l = vs(501, 9)
    S.limits.update({i: m, j: n, k: n, l: suc(n)})
    Z, O = S.Z, S.O
    nv, mv, v, w, d = map(num, [n, m, V0, W0, D0])
    pn, pv = assume('positive length', LT(Z, n)), assume('positive scale', LT(Z, V0))
    a = atom('entry', 2)
    bad = atom('failure', 1)
    row = Scan('row', j, [i], a(i, j))
    column = Scan('column', i, [j], a(i, j))
    cross = Scan('pair', i, [j, k], a(i, k) * a(i, j))
    mix = Scan('mixed', i, [j, l], row(l) * a(i, j))
    first = Scan('first', i, [l], row(l))
    second = Scan('second', i, [l], row(l).sq())
    count = Scan('failures', i, [], bad(i))
    b = bad(i)
    point = given('entry bound', [i, j], le(a(i, j), twofold(v)))
    mean = given('column sum', [j], eq(column(), mv * w))
    moment = given('distinct columns', [j, k], implies(lt(k, j), eq(cross(), mv * w.sq())))
    event = given('failure definition', [i], either(eq(b, Z), both(eq(b, O),
          le(nv * v + d * row(), d * nv * w))))
    ctx = locals()
    mp = mixed(ctx)
    first_end = first_moment(ctx)
    bound = second_moment(ctx, mp)
    result = tail(ctx, first_end, bound)
    return close([n, m, V0, W0, D0], result.pr)


def mixed(c):
    j, k, l, i, n, m, w, mv, a, row, mix, cross, moment = [c[t] for t in
        'j k l i n m w mv a row mix cross moment'.split()]
    Z = S.Z

    def initial(e):
        return eqop(row.zero.use(e), refl(e(a(i, j))), mul)
    z = integrate(prove([j, i], eq(row(Z) * a(i, j), Z), lambda e:
        as_eq(initial(e), mul(e(row(Z)), e(a(i, j))), Z)), i, [(mix, {l: Z})])

    def edge(e):
        factor = e(a(i, j))
        return as_eq(eqop(row.step.use(e, {j: k}), refl(factor), mul),
            mul(e(row(suc(k))), factor), add(mul(e(row(k)), factor), mul(e(a(i, k)), factor)))
    law = eq(row(suc(k)) * a(i, j), row(k) * a(i, j) + a(i, k) * a(i, j))
    inc = integrate(prove([j, k, i], law, edge), i, [(mix, {l: suc(k)}), (mix, {l: k}), cross])

    def base(e):
        return as_eq(z.use(e), e(mix(None, {l: Z})), e(num(Z) * mv * w.sq()))

    def step(e, old):
        h = e.bound(k, j)
        e.bound(k, n, lt_trans(h, e.bound(j, n)))
        pairval = use(moment.use(e), h)
        val = trans(inc.use(e), eqop(old, pairval, add))
        return as_eq(val, e(mix(None, {l: suc(k)})), e(num(suc(k)) * mv * w.sq()))
    rule = rolling([j], k, j, eq(mix(None, {l: k}), num(k) * mv * w.sq()), base, step)
    return at_end(rule, k, j)


def first_moment(c):
    i, j, l, n, m, w, mv, row, column, first, mean = [c[t] for t in
        'i j l n m w mv row column first mean'.split()]
    Z = S.Z
    z = integrate(row.zero, i, [(first, {l: Z})])
    edge = integrate(row.step, i, [(first, {l: j}), (first, {l: suc(j)}), column])

    def base(e):
        return as_eq(z.use(e), e(first(None, {l: Z})), e(num(Z) * mv * w))

    def step(e, old):
        v = trans(edge.use(e), eqop(old, mean.use(e), add))
        return as_eq(v, e(first(None, {l: suc(j)})), e(num(suc(j)) * mv * w))
    return at_end(rolling([], j, n, eq(first(None, {l: j}), num(j) * mv * w), base, step), j, n)


def second_moment(c, mp):
    i, j, l, n, m, w, v, mv, a, row, mix, second, point = [c[t] for t in
        'i j l n m w v mv a row mix second point'.split()]
    Z = S.Z
    z = integrate(prove([i], eq(row(Z).sq(), Z), lambda e: as_eq(
        eqop(row.zero.use(e), row.zero.use(e), mul), power(e(row(Z))), Z)), i, [(second, {l: Z})])
    extra = twofold(v).sq()
    f = le(row(suc(j)).sq(), row(j).sq() + twofold(row(j) * a(i, j)) + extra)

    def square(e):
        r = e(row(j))
        t = e(a(i, j))
        read = row.step.use(e)
        raw = square_le(point.use(e))
        expanded = plus_bounds(pa(15, add(power(r), twice(mul(r, t)))), raw)
        return left(flip(eqop(read, read, mul)), P.adjust(expanded, power(add(r, t)), e(f[2])))
    edge = integrate(prove([j, i], f, square), i, [(second, {l: j}), (second, {l: suc(j)}), (mix, {l: j})])

    def ceiling(t):
        t = num(t)
        return mv * (t * w).sq() + t * mv * extra

    def base(e):
        return same_le(as_eq(z.use(e), e(second(None, {l: Z})), e(ceiling(Z))))

    def step(e, old):
        eqn = mp.use(e)
        pair0 = eqop(eqn, eqn, add)
        hi = plus_bounds(plus_bounds(old, same_le(pair0)), pa(15, e(mv * extra)))
        gap = mul(m, power(e(w)))
        total = combine_bounds(edge.use(e), hi)
        return P.adjust(le_le(total, D.in_sum(D.data(total)[0], gap)),
                 e(second(None, {l: suc(j)})), e(ceiling(suc(j))))
    return at_end(rolling([], j, n, le(second(None, {l: j}), ceiling(j)), base, step), j, n)


def tail(c, mean, bound):
    i, j, l, n, m, w, v, d, mv, nv, row, bad, first, second, count, event, pn, pv = [c[t] for t in
        'i j l n m w v d mv nv row bad first second count event pn pv'.split()]
    cost = (nv * v).sq()
    center = d * nv * w
    lhs = bad(i) * cost + twofold(d * row() * center)
    rhs = d.sq() * row().sq() + center.sq()

    def point(e):
        obs = event.use(e)
        zero_case, one_case = W.expr[obs.f][1:]

        def put(eq, pr):
            fixed = P.adjust(pr, add(mul(D.data(eq)[1], e(cost)), e(twofold(d * row() * center))), e(rhs))
            return left(lift(flip(eq), lambda t: add(mul(t, e(cost)), e(twofold(d * row() * center)))), fixed)
        base = put(hyp(zero_case), P.nonnegative(e(d * row()), e(center)))
        one, sep = split(hyp(one_case))
        hit = put(one, separated(e(nv * v), e(d * row()), e(center), sep))
        return cases(obs, base, hit)
    summed = integrate(prove([i], le(lhs, rhs), point), i, [count, (first, {l: n}), (second, {l: n})])
    target = le(nv * count(), twofold(twofold(d.sq() * mv)))

    def finish(e):
        inequality = summed.use(e)
        high = plus_bounds(P.scale(e(d.sq()), bound.use(e)), pa(15, e(mv * center.sq())))
        upper = combine_bounds(inequality, high)
        first_eq = mean.use(e)
        extra = e(twofold(d * (nv * mv * w) * center))
        rest = e(nv * v.sq() * target[2])
        rewrite = lift(first_eq, lambda t: add(e(count() * cost), twice(mul(mul(e(d), t), e(center)))))
        updated = left(rewrite, P.adjust(upper, D.data(rewrite)[0], add(rest, extra)))
        core = P.cancel(updated, e(count() * cost), rest, extra)
        return small_count(n, (e(count()), e(target[2])), e(v), pn, pv, core)
    return prove([], target, finish)


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(build())
