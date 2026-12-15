"""List bound using common events and the running dot product."""
from toolsum import *


def build():
    n, m, g, H0, D0, i, j, k, l = vs(501, 9)
    Z, O = S.Z, S.O
    # n is the nonzero parameter count, g the field size, m=gn.
    S.limits.update({i: m, j: n, k: n, l: suc(n)})
    nn, mm, gg, h, d = map(num, [n, m, g, H0, D0])
    assume("positive length", LT(Z, n))
    pg = assume('positive field size', LT(Z, g))
    size = assume('number of tests', EQ(m, mul(g, n)))
    price = assume('degree guard', LE(twice(mul(H0, power(D0))), n))
    b = atom('active', 1)
    u = atom('success', 2)
    v = atom('loss', 2)
    r = atom('repeated word', 2)
    count = Scan('active count', j, [], b(j))
    yes = Scan('column success', j, [i], u(i, j))
    no = Scan('column loss', j, [i], v(i, j))
    win = Scan('row success', i, [j], u(i, j))
    lose = Scan('row loss', i, [j], v(i, j))
    reps = Scan('repetitions', k, [j], r(j, k))
    pair0 = Scan('matching signs', i, [j, k], u(i, k) * u(i, j) + v(i, k) * v(i, j))
    mix = Scan('dot', i, [j, l], yes(l) * u(i, j) + no(l) * v(i, j))
    gram = Scan('squares', i, [l], yes(l) * yes() + no(l) * no())
    grand = Scan('total success', i, [l], yes(l))
    lost = Scan('total loss', i, [l], no(l))
    n0 = count()
    part = given('split into wins and losses', [i, j], eq(u(i, j) + v(i, j), b(j)))
    score = given('correlation', [j], le(d * lose() + mm * b(j), d * win()))
    rep = given('few repeats', [j], le(reps(), h * b(j)))
    coeff = mm + gg * h
    same = given('pair agreement', [j, k], le(twofold(pair0()), b(k) * b(j) * coeff + mm * r(j, k)))
    c = locals()
    mass = integrate(part, j, [yes, no, count])
    one = matches(c)
    many = energy(c, one)
    whole = score_sum(c)
    lower = lower_bound(c, mass, whole)
    result = conclude(c, lower, many)
    return close([n, m, g, H0, D0], result.pr)


def matches(c):
    i, j, k, l, n, m, u, v, b, r, yes, no, count, reps, pair0, mix, rep, same, coeff, h, mm, n0 = [
        c[t] for t in 'i j k l n m u v b r yes no count reps pair0 mix rep same coeff h mm n0'.split()]
    Z = S.Z

    def dot(t):
        return yes(t) * u(i, j) + no(t) * v(i, j)

    def term(e, t):
        return as_eq(t, e(dot(Z)), Z)

    def zero(e):
        return term(e, eqop(eqop(yes.zero.use(e), refl(e(u(i, j))), mul),
                         eqop(no.zero.use(e), refl(e(v(i, j))), mul), add))
    base0 = integrate(prove([j, i], eq(dot(Z), Z), zero), i, [(mix, {l: Z})])

    def edge(e):
        a, b0 = (eqop(s.step.use(e, {j: k}), refl(e(x(i, j))), mul) for s, x in [(yes, u), (no, v)])
        return as_eq(eqop(a, b0, add), e(dot(suc(k))), e(dot(k) + pair0.weight))
    diff = integrate(prove([j, k, i], eq(dot(suc(k)), dot(k) + pair0.weight), edge), i,
                [(mix, {l: k}), (mix, {l: suc(k)}), pair0])

    def left0(t):
        return twofold(mix(None, {l: t}))

    def right0(t):
        return count(t) * b(j) * coeff + mm * reps(t)

    def start(e):
        z = base0.use(e)
        y = count.zero.use(e)
        w = reps.zero.use(e)
        lhs = as_eq(eqop(z, z, add), e(left0(Z)), Z)
        rhs = eqop(lift(y, lambda a: mul(mul(a, e(b(j))), e(coeff))), lift(w, lambda a: mul(m, a)), add)
        return same_le(trans(lhs, flip(as_eq(rhs, e(right0(Z)), Z))))

    def step(e, old):
        first = diff.use(e)
        second = count.step.use(e, {j: k})
        third = reps.step.use(e)
        plus = plus_bounds(old, same.use(e))
        lhs = eqop(first, first, add)
        rhs = eqop(lift(second, lambda a: mul(mul(a, e(b(j))), e(coeff))),
                 lift(third, lambda a: mul(m, a)), add)
        return right(flip(rhs), left(flip(lhs), P.adjust(plus, D.data(lhs)[1], D.data(rhs)[1])))
    row = at_end(rolling([j], k, n, le(left0(k), right0(k)), start, step), k, n)
    out = b(j) * (n0 * coeff + mm * h)

    def final(e):
        top = plus_bounds(pa(15, e(n0 * b(j) * coeff)), P.scale(m, rep.use(e)))
        return P.adjust(le_le(row.use(e), top), e(left0(n)), e(out))
    return prove([j], le(left0(n), out), final)


def energy(c, one):
    i, j, l, n, m, u, v, b, yes, no, count, mix, gram, coeff, h, mm, n0 = [
        c[t] for t in 'i j l n m u v b yes no count mix gram coeff h mm n0'.split()]
    Z = S.Z

    def dot(t):
        return yes(t) * yes() + no(t) * no()

    def zero(e):
        raw = eqop(eqop(yes.zero.use(e), refl(e(yes())), mul),
                 eqop(no.zero.use(e), refl(e(no())), mul), add)
        return as_eq(raw, e(dot(Z)), Z)
    base0 = integrate(prove([i], eq(dot(Z), Z), zero), i, [(gram, {l: Z})])
    change = mix.weight.sub(l, n)

    def edge(e):
        a, b0 = (eqop(s.step.use(e), refl(e(s())), mul) for s in [yes, no])
        return as_eq(eqop(a, b0, add), e(dot(suc(j))), e(dot(j) + change))
    diff = integrate(prove([j, i], eq(dot(suc(j)), dot(j) + change), edge), i,
                [(gram, {l: j}), (gram, {l: suc(j)}), (mix, {l: n})])
    coeff1 = n0 * coeff + mm * h

    def left0(t):
        return twofold(gram(None, {l: t}))

    def right0(t):
        return count(t) * coeff1

    def start(e):
        z = base0.use(e)
        y = count.zero.use(e)
        lhs = as_eq(eqop(z, z, add), e(left0(Z)), Z)
        rhs = lift(y, lambda a: mul(a, e(coeff1)))
        return same_le(trans(lhs, flip(as_eq(rhs, e(right0(Z)), Z))))

    def step(e, old):
        first = diff.use(e)
        second = count.step.use(e)
        plus = plus_bounds(old, one.use(e))
        lhs = eqop(first, first, add)
        rhs = lift(second, lambda a: mul(a, e(coeff1)))
        return right(flip(rhs), left(flip(lhs), P.adjust(plus, D.data(lhs)[1], D.data(rhs)[1])))
    return at_end(rolling([], j, n, le(left0(j), right0(j)), start, step), j, n)


def score_sum(c):
    i, j, l, n, m, u, v, b, yes, no, win, lose, grand, lost, count, mm, d, score = [
        c[t] for t in 'i j l n m u v b yes no win lose grand lost count mm d score'.split()]
    Z = S.Z

    def change(a, cumulative, straight):
        z = integrate(a.zero, i, [(cumulative, {l: Z})])
        adv = integrate(a.step, i, [(cumulative, {l: j}), (cumulative, {l: suc(j)}), straight])
        return z, adv
    zu, du = change(yes, grand, win)
    zv, dv = change(no, lost, lose)

    def left0(t):
        return d * lost(None, {l: t}) + mm * count(t)

    def right0(t):
        return d * grand(None, {l: t})

    def start(e):
        z = eqop(lift(zv.use(e), lambda y: mul(e(d), y)),
               lift(count.zero.use(e), lambda y: mul(m, y)), add)
        w = lift(zu.use(e), lambda y: mul(e(d), y))
        return same_le(trans(as_eq(z, e(left0(Z)), Z), flip(as_eq(w, e(right0(Z)), Z))))

    def step(e, old):
        lhs = eqop(lift(dv.use(e), lambda y: mul(e(d), y)),
               lift(count.step.use(e), lambda y: mul(m, y)), add)
        rhs = lift(du.use(e), lambda y: mul(e(d), y))
        plus = plus_bounds(old, score.use(e))
        return right(flip(rhs), left(flip(lhs), P.adjust(plus, D.data(lhs)[1], D.data(rhs)[1])))
    return at_end(rolling([], j, n, le(left0(j), right0(j)), start, step), j, n)


def lower_bound(c, mass, whole):
    i, j, l, n, m, yes, no, grand, lost, gram, mm, d, n0 = [
        c[t] for t in 'i j l n m yes no grand lost gram mm d n0'.split()]
    u, v = yes(), no()
    lhs = twofold(d * n0 * u) + d.sq() * n0.sq()
    rhs = twofold(d * n0 * v) + twofold(d.sq() * (u.sq() + v.sq())) + n0.sq()

    def point(e):
        # (Du - Dv - N)^2 >= 0
        base = P.nonnegative(e(d * u), e(d * v + n0))
        extra = e(d.sq() * (u.sq() + v.sq()))
        added = plus_bounds(base, pa(15, extra))
        t = lift(mass.use(e), lambda w: add(e(twofold(d * n0 * u)), mul(e(d.sq()), power(w))))
        return left(t, P.adjust(added, D.data(t)[0], e(rhs)))
    inequality = prove([i], le(lhs, rhs), point)
    summed = integrate(inequality, i, [(grand, {l: n}), (lost, {l: n}), (gram, {l: n})])
    target = le(mm * n0.sq() + mm * d.sq() * n0.sq(), twofold(d.sq() * gram(None, {l: n})))

    def finish(e):
        score = P.scale(e(twofold(n0)), whole.use(e))
        combined = plus_bounds(score, summed.use(e))
        x, y = e(target[1]), e(target[2])
        extra = e(mm * n0.sq() + twofold(d * n0 * grand(None, {l: n})) + twofold(d * n0 * lost(None, {l: n})))
        return P.cancel(combined, x, y, extra)
    return prove([], target, finish)


def conclude(c, lower, upper):
    n, m, g, h, gg, d, nn, mm, n0, pg, size, price = [
        c[t] for t in 'n m g h gg d nn mm n0 pg size price'.split()]
    target = le(n0, twofold(h * d.sq()))

    def finish(e):
        high = P.scale(e(d.sq()), upper.use(e))
        comb = combine_bounds(lower.use(e), high)
        first = P.cancel(comb, e(mm * n0.sq()), e(d.sq() * n0 * (n0 * gg * h + mm * h)), e(mm * d.sq() * n0.sq()))
        # Remove the term with repeated coordinates using 2hD² <= n.
        val = e(n0)
        both0 = plus_bounds(first, first)
        scaled = P.scale(e(gg * n0.sq()), price)
        scaled = right(lift(flip(size), lambda t: mul(t, power(val))),
                     P.adjust(scaled, D.data(scaled)[1], mul(mul(g, n), power(val))))
        together = plus_bounds(both0, scaled)
        triple = P.cancel(together, e(mm * n0.sq()), e(mm * n0 * target[2]),
                     e(mm * n0.sq() + twofold(d.sq() * n0.sq() * gg * h)))
        return caseZero(val, lambda eq: left(eq, pa(5, e(target[2]))), lambda pos:
                  cancel_times(pos_product(H(flip(size), pos_product(pg, hyp(LT(S.Z, n)))), pos),
                      P.adjust(triple, mul(mul(m, val), val), mul(mul(m, val), e(target[2])))))
    return prove([], target, finish)


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(build())
