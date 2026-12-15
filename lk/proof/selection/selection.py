"""Generate the four input estimates of the list proof by least witnesses."""
from anchor import *
from toolsum import twofold


def tag(k, *args):
    return R(address(k, args), W.Z)


def active(j):
    return tag(0, j)


def ok(j, p):
    return tag(11, j, p)


def yes(i, p):
    return tag(12, i, p)


def any_at(j):
    u = V(1911)
    return Bex(u, bank, ok(j, u))


def pick(j, p):
    z = V(1912)
    return AND(ok(j, p), Ball(z, p, -ok(j, z)))


def has(j):
    u = V(1911)
    return Bex(u, bank, pick(j, u))


def chosen(j, test):
    u = V(1911)
    return Bex(u, bank, AND(pick(j, u), test(u)))


def win(i, j):
    return chosen(j, lambda p: yes(i, p))


def loss(i, j):
    return chosen(j, lambda p: -yes(i, p))


def again(j, k):
    return chosen(j, lambda p: ok(k, p))


def least():
    # If there were no first acceptable word, all prefixes would be empty.
    j, a, t, b = map(V, [1910, 1911, 1913, 1912])
    goal = has(j)

    def I(t):
        return Ball(a, t, IF(LT(a, bank), -ok(j, a)))

    def wrap(t, v):
        return gen(a, intros([LT(a, t), LT(a, bank)], v))
    start = wrap(W.Z, absurd(hyp(LT(a, W.Z)), pa(5, a), -ok(j, a)))
    ih = hyp(I(t))
    la = hyp(LT(a, bank))
    early = use(inst(ih, a, hyp(LT(a, t))), la)
    lb = hyp(LT(b, a))
    earlier = gen(b, intro(lb.f, use(inst(ih, b, H(hyp(EQ(a, t)), lb)), lt_trans(lb, la))))
    first = give(goal, a, la, pair(hyp(ok(j, a)), earlier))
    last = prove_by_contra(ok(j, a), first, hyp(-goal))
    step = cases(use(at(D.last, a, t), hyp(LT(a, suc(t)))), early, last)
    all_ = at(induction(t, I(t), start, wrap(suc(t), step)), bank)

    def hit(lb, entry):
        return prove_by_contra(-goal, entry, use(inst(all_, b, lb), lb))
    return gen(j, intro(any_at(j), get(hyp(any_at(j)), b, hit)))


def unique(j, p, q, r, s):
    a, b = split(r)
    c, d = split(s)
    return tri(p, q, lambda h: absurd(a, inst(d, p, h), EQ(p, q)), lambda e: e,
                         lambda h: absurd(c, inst(b, q, h), EQ(p, q)))


def direct(j, l, r):
    return use(proj(inst(iff, j, l), 1), r)


def enabled(j, l, h):
    return use(at(minimum, j), use(proj(inst(iff, j, l), 0), h))


def compare_bit(e, j, p, lp, sel, t, test, other):
    x = V(1914)
    f = chosen(j, test)

    def good(h):
        return trans(value(e, t, give(f, p, lp, pair(sel, h))), flip(value(e, other, h)))

    def bad(h):
        def extract(_, both):
            a, b = split(both)
            return rw(unique(j, x, p, a, sel), test, b)
        no = prove_by_contra(f, get(hyp(f), x, extract), h)
        return trans(value(e, t, no), flip(value(e, other, h)))
    return by_cases(test(p), good, bad)


def empty(e, j, lj, t, test, off):
    x = V(1914)

    def extract(lx, h):
        return give(any_at(j), x, lx, proj(proj(h, 0), 0))
    n = direct(j, lj, get(hyp(chosen(j, test)), x, extract))
    return value(e, t, prove_by_contra(chosen(j, test), n, off))


def build():
    global bank, iff, minimum
    n, m, g, h, d, i, j, k, p, r, bank = vs(501, 11)
    S.limits.update({i: m, j: n, k: n, p: bank, r: bank})
    home = Actual({'active': active, 'win': win, 'loss': loss, 'repeat': again, 'test': yes,
                 'reverse': lambda i, p: -yes(i, p), 'eligible': ok})
    home.binder = lambda t: {'wins': 7, 'losses': 8, 'repeats': 9, 'matches': 10}.get(t.name, t.tag + 14)
    b, u, v, w = [atom(name, arity) for name, arity in [('active', 1), ('win', 2), ('loss', 2), ('repeat', 2)]]
    x, y, a = [atom(name, 2) for name in ['test', 'reverse', 'eligible']]

    def dot(u, v, k, j):
        return u(i, k) * u(i, j) + v(i, k) * v(i, j)
    U = Scan('wins', i, [j], u(i, j))
    V0 = Scan('losses', i, [j], v(i, j))
    W0 = Scan('repeats', k, [j], w(j, k))
    A0 = Scan('matches', i, [j, k], dot(u, v, k, j))
    X = Scan('pass', i, [p], x(i, p))
    Y = Scan('fail', i, [p], y(i, p))
    Z = Scan('freq', k, [p], a(k, p))
    Q = Scan('pair', i, [p, r], dot(x, y, r, p))
    iff = assume('active exactly when eligible', Ball(j, n, AND(IF(active(j), any_at(j)), IF(any_at(j), active(j)))))
    minimum = least()
    D0, M, H0, G = map(num, [d, m, h, g])
    quality = given('score', [j, p], implies(ok(j, p), le(D0 * Y() + M, D0 * X())))
    count = given('roots', [j, p], implies(ok(j, p), le(Z(), H0)))
    price = M + G * H0
    pairtest = given('different words', [j, k, p, r], implies(ok(j, p), implies(ok(k, r),
                  implies(-ok(k, p), le(twofold(Q()), price)))))

    def part(e):
        lj = e.bound(j, n)

        def off(o):
            l = empty(e, j, lj, u(i, j), lambda p: yes(i, p), o)
            z = empty(e, j, lj, v(i, j), lambda p: -yes(i, p), o)
            return combine(eqop(l, z, add), pa(1, W.Z), flip(value(e, b(j), o)))

        def on(on0):
            def got(lp, s):
                def positive(h0):
                    f = give(win(i, j), p, lp, pair(s, h0))

                    def extract(_, both):
                        chosen0, negative = split(both)
                        return rw(unique(j, r, p, chosen0, s), lambda z: -yes(i, z), negative)
                    g0 = prove_by_contra(loss(i, j), h0, get(hyp(loss(i, j)), r, extract))
                    return combine(eqop(value(e, u(i, j), f), value(e, v(i, j), g0), add), pa(1, W.O))

                def negative(h0):
                    f = give(loss(i, j), p, lp, pair(s, h0))

                    def extract(_, both):
                        chosen0, pos = split(both)
                        return rw(unique(j, r, p, chosen0, s), lambda z: yes(i, z), pos)
                    g0 = prove_by_contra(win(i, j), get(hyp(win(i, j)), r, extract), h0)
                    return combine(eqop(value(e, u(i, j), g0), value(e, v(i, j), f), add), smooth.zero_l(W.O))
                return trans(by_cases(yes(i, p), positive, negative), flip(value(e, b(j), on0)))
            return get(enabled(j, lj, on0), p, got)
        return by_cases(active(j), on, off)
    split0 = prove([i, j], eq(u(i, j) + v(i, j), b(j)), part)

    def bound(e, t):
        tab, args = t.parts
        return apply(inst(at(home.limits[tab], *args), e(t), e.proof(t)[0]), e.proof(t)[1])

    def match_limited(e):
        # Each agreement contributes at most one active flag.
        vals = []
        for t in (u, v):
            one = bound(e, t(i, k))
            vals.append(right(trans(pa(12, W.O, e(t(i, j))), pa(10, e(t(i, j)))), prod_bound(one, pa(15, e(t(i, j))))))
        return right(split0.use(e), plus_bounds(*vals))
    bound0 = integrate(prove([j, k, i], le(A0.weight, b(j)), match_limited), i, [A0])

    def transfer(axis, scan, candidate, fn):
        return integrate(prove([axis], eq(scan.weight, candidate.weight), fn), axis, [scan, candidate])

    def sign(e, j, p, t, z):
        test = (lambda p: yes(i, p)) if t == u else (lambda p: -yes(i, p))
        return compare_bit(e, j, p, hyp(LT(p, bank)), hyp(pick(j, p)), t(i, j), test, z(i, p))
    xu = transfer(i, U, X, lambda e: sign(e, j, p, u, x))
    yv = transfer(i, V0, Y, lambda e: sign(e, j, p, v, y))
    zw = transfer(k, W0, Z, lambda e: compare_bit(e, j, p, hyp(LT(p, bank)), hyp(pick(j, p)), w(j, k),
                                                lambda p: ok(k, p), a(k, p)))

    def cmp(e):
        def half(t, z):
            return eqop(sign(e, k, r, t, z), sign(e, j, p, t, z), mul)
        return eqop(half(u, x), half(v, y), add)
    qa = transfer(i, A0, Q, cmp)
    # The hypotheses of these integrations are discharged when the
    # corresponding chosen witnesses are unpacked.
    def vanished(axis, scan, test):
        fn = lambda e: empty(e, j, hyp(LT(j, n)), scan.weight, test, hyp(-active(j)))
        return integrate(prove([axis], eq(scan.weight, W.Z), fn), axis, [scan])
    v0 = vanished(i, V0, lambda p: -yes(i, p))
    w0 = vanished(k, W0, lambda p: ok(k, p))

    def score(e):
        def off(o):
            none = as_eq(v0.use(e), e(V0()), W.Z)
            l = eqop(lift(none, lambda z: mul(d, z)), lift(value(e, b(j), o), lambda z: mul(m, z)), add)
            return left(flip(as_eq(l, e(D0 * V0() + M * b(j)), W.Z)), pa(5, e(D0 * U())))

        def on(o):
            def got(lp, s):
                e.bound(p, bank, lp)
                rating = use(quality.use(e), proj(s, 0))
                lhs = eqop(lift(yv.use(e), lambda z: mul(d, z)),
                      trans(lift(value(e, b(j), o), lambda z: mul(m, z)), pa(10, m)), add)
                rhs = lift(xu.use(e), lambda z: mul(d, z))
                return e.finish(right(flip(rhs), left(flip(lhs), rating)))
            # Remove temporary reads inside the scope of the chosen word.
            return local(e, enabled(j, e.bound(j, n), o), p, got)
        return by_cases(active(j), on, off)

    def local(e, pr, p, fn):
        old = e.hidden
        e.hidden = []

        def got(l, s):
            out = cut(l, cut(s, fn(l, s)))
            for atom in e.hidden:
                del e.bind[atom]
            e.hidden = old
            e.bounds.pop((p, bank), None)
            return out
        return get(pr, p, got)
    scored = prove([j], le(D0 * V0() + M * b(j), D0 * U()), score)

    def frequency(e):
        def off(o):
            return left(flip(as_eq(w0.use(e), e(W0()), W.Z)), pa(5, e(H0 * b(j))))

        def on(o):
            def got(lp, s):
                e.bound(p, bank, lp)
                cap = use(count.use(e), proj(s, 0))
                rhs = trans(lift(value(e, b(j), o), lambda z: mul(h, z)), pa(10, h))
                return e.finish(right(flip(rhs), left(flip(zw.use(e)), cap)))
            return local(e, enabled(j, e.bound(j, n), o), p, got)
        return by_cases(active(j), on, off)
    freq = prove([j], le(W0(), H0 * b(j)), frequency)

    def match_other(e):
        vals = []
        for t in (u, v):
            one = bound(e, t(i, j))
            vals.append(right(pa(10, e(t(i, k))), prod_bound(pa(15, e(t(i, k))), one)))
        return right(split0.use(e, {j: k}), plus_bounds(*vals))
    bound1 = integrate(prove([j, k, i], le(A0.weight, b(k)), match_other), i, [A0])
    right0 = b(k) * b(j) * price + M * w(j, k)

    def pair_score(e):
        def off(rule, t, no):
            zero = trans(lift(value(e, b(t), no), lambda z: mul(m, z)), pa(9, m))
            low = right(zero, rule.use(e))
            return le_le(right(pa(1, W.Z), plus_bounds(low, low)), pa(5, e(right0)))

        def on(aj, ak):
            rep = w(j, k)
            bv = eqop(value(e, b(k), ak), value(e, b(j), aj), mul)

            def rhs(agree):
                return eqop(lift(bv, lambda z: mul(z, e(price))),
                            lift(value(e, rep, agree), lambda z: mul(m, z)), add)

            def repeated(agree):
                ub = right(trans(lift(value(e, b(j), aj), lambda z: mul(m, z)), pa(10, m)), bound0.use(e))
                two = plus_bounds(ub, ub)
                t = le_le(two, plus_bounds(D.in_sum(m, mul(g, h)), pa(15, m)))
                return right(flip(as_eq(rhs(agree), e(right0), add(e(price), m))), t)

            def different(no):
                def first(lp, chosen_p):
                    e.bound(p, bank, lp)
                    yes = ok(k, p)
                    hit = give(again(j, k), p, lp, pair(chosen_p, hyp(yes)))
                    absent = prove_by_contra(yes, hit, no)

                    def second(lr, chosen_r):
                        e.bound(r, bank, lr)
                        raw = apply(pairtest.use(e), proj(chosen_p, 0), proj(chosen_r, 0), absent)
                        result = left(flip(lift(qa.use(e), twice)), raw)
                        return e.finish(right(flip(as_eq(rhs(no), e(right0), e(price))), result))
                    return local(e, enabled(k, e.bound(k, n), ak), r, second)
                return local(e, enabled(j, e.bound(j, n), aj), p, first)
            return by_cases(again(j, k), repeated, different)
        return by_cases(active(j), lambda aj: by_cases(active(k), lambda ak: on(aj, ak),
             lambda o: off(bound1, k, o)), lambda o: off(bound0, j, o))
    matches = prove([j, k], le(twofold(A0()), right0), pair_score)
    return close([n, m, g, h, d, bank], pack(split0.pr, scored.pr, freq.pr, matches.pr))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(build())
