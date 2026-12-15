"""One common parameter and anchor from local failures and competitors.
A charge names the underlying curve. Distinct anchors cannot use the same
charge at a fixed location and parameter. No rescaling lemma is needed.
"""
from actual import *
from toolsum import twofold
import sums as S


def tagged(tag, *args):
    return R(address(tag, args), W.Z)


def bad(y, r):
    return tagged(16, y, r)


def rivals(y, r, c):
    return tagged(17, y, r, c)


def miss(y, c, z):
    return tagged(18, y, c, z)


def send(y, c, z, r):
    return tagged(19, y, c, z, r)


def seen(t, c, z):
    a = V(570)
    return Bex(a, t, miss(a, c, z))


def init_anchor(path):
    init(path)
    home = Actual({'bad': bad, 'rivals': rivals, 'miss': miss, 'charge': send, 'union': seen})
    home.binder = lambda t: {'curves': 8, 'per curve': 4}.get(t.name, t.tag + 10)
    return home


def value(e, t, proof):
    g = e.proof(t)[1]
    return use(proj(g, 0 if proof.f == -W.expr[proj(g, 0).f][1] else 1), proof)


def get_empty(f, k):
    counter = get(hyp(f), k, lambda l, _: absurd(l, pa(5, k), -EQ(W.Z, W.Z)))
    return prove_by_contra(f, refl(W.Z), counter)


def dominates(scan, axes, i, test, emit):
    # A hit at i forces the final prefix count to be positive.
    n = S.limits[i]

    def goal(t):
        return implies(test(t), lt(W.Z, scan(t)))

    def start(e):
        return intro(test(W.Z), absurd(hyp(test(W.Z)), get_empty(test(W.Z), V(574)), LT(W.Z, e(scan(W.Z)))))

    def step(e, old):
        a = V(574)

        def got(la, hit):
            val = scan.weight
            high = scan.step.use(e)

            def before(li):
                oldhit = give(test(i), a, li, hit)
                return H(flip(high), lt_le(use(old, oldhit), D.in_sum(e(scan(i)), e(val))))

            def here(eq1):
                at_i = emit(e, a, hit, eq1)
                one = value(e, val, at_i)
                last = H(flip(one), pa(6))
                return H(flip(high), lt_le(last, right(pa(3, e(val), e(scan(i))), D.in_sum(e(val), e(scan(i))))))
            return cases(use(at(D.last, a, i), la), before(hyp(LT(a, i))), here(hyp(EQ(a, i))))
        return intro(test(suc(i)), get(hyp(test(suc(i))), a, got))
    return at_end(rolling(axes, i, n, goal(i), start, step), i, n)


def sparse(c0):
    # Along each curve, the charge matrix has at most one occupied row.
    y, c, z, r, m, b, a, f, col, inside, unique = [c0[k] for k in
        'y c z r m b a f col inside unique'.split()]
    axes = [y, c, r]
    bound = b(y, r) + a(y, r, c)

    def earlier(t):
        return Bex(V(570), t, send(y, c, V(570), r))

    def goal(t):
        return both(le(col(t), bound), implies(-earlier(t), eq(col(t), S.Z)))

    def start(e):
        zero = col.zero.use(e)
        return pair(left(flip(zero), pa(5, e(bound))), intro(-earlier(S.Z), zero))

    def step(e, prev):
        total, none = split(prev)
        eqn = col.step.use(e)
        bit = f(y, c, z, r)

        def no(absent):
            vanish = value(e, bit, absent)
            eq0 = combine(eqn, lift(vanish, lambda w: add(e(col(z)), w)), pa(1, e(col(z))))
            prevhit = hyp(earlier(z))
            late = get(prevhit, V(574), lambda l, p: give(earlier(suc(z)), V(574), lt_trans(l, at(D.gt, z)), p))
            missing = prove_by_contra(earlier(z), late, hyp(-earlier(suc(z))))
            return pair(left(flip(eq0), total), intro(-earlier(suc(z)), trans(eq0, use(none, missing))))

        def yes(hit):
            def prior(l, p):
                t = V(574)
                same = apply(many(unique, (y, e.bound(y, S.limits[y])), (c, e.bound(c, S.limits[c])),
                       (r, e.bound(r, m)), (t, lt_trans(l, e.bound(z, m))), (z, e.bound(z, m))), p, hit)
                return L(same, l)
            no_old = prove_by_contra(earlier(z), get(hyp(earlier(z)), V(574), prior), pa(15, z))
            new = give(earlier(suc(z)), z, at(D.gt, z), hit)
            eq1 = combine(eqn, eqop(use(none, no_old), value(e, bit, hit), add), smooth.zero_l(W.O))
            raw = use(many(inside, (y, e.bound(y, S.limits[y])), (c, e.bound(c, S.limits[c])),
                     (z, e.bound(z, m)), (r, e.bound(r, m))), hit)
            x, t = b(y, r), a(y, r, c)
            ab = left(value(e, x, hyp(bad(y, r))), D.in_sum(e(x), e(t)))
            ba = left(value(e, t, hyp(rivals(y, r, c))), right(pa(3, e(t), e(x)), D.in_sum(e(t), e(x))))
            top = left(flip(eq1), cases(raw, ab, ba))
            vacuous = intro(-earlier(suc(z)), absurd(new, hyp(-earlier(suc(z))), EQ(e(col(suc(z))), W.Z)))
            return pair(top, vacuous)
        return by_cases(send(y, c, z, r), yes, no)
    both0 = at_end(rolling(axes, z, m, goal(z), start, step), z, m)
    return prove(axes, le(col(), bound), lambda e: proj(both0.use(e), 0))


def charge(c0):
    y, c, z, r, m, b, a, f, col, row, covered, err, fe, cb, ca, rc, cc, rect, k = [c0[t] for t in
        'y c z r m b a f col row covered err fe cb ca rc cc rect k'.split()]
    axes = [y, c]

    def hit(t):
        return Bex(V(570), t, send(y, c, z, V(570)))

    def emit(e, t, p, eqn):
        return rw(eqn, lambda j: send(y, c, z, j), p)
    low = dominates(row, [y, c, z], r, hit, emit)

    def below(e):
        def yes(h):
            p = use(many(covered, (y, e.bound(y, S.limits[y])), (c, e.bound(c, S.limits[c])),
                              (z, e.bound(z, m))), h)
            return left(flip(value(e, err(y, c, z), h)), use(pa(7, e(row())), use(low.use(e), p)))

        def no(h):
            return left(flip(value(e, err(y, c, z), h)), pa(5, e(row())))
        return by_cases(miss(y, c, z), yes, no)
    first = integrate(prove([y, c, z], le(err(y, c, z), row()), below), z, [fe, rc])
    high = integrate(sparse(c0), r, [cc, cb, ca])
    same = switch(axes, z, r, col, cc, row, rc, rect, k)

    def combine0(e):
        one = first.use(e)
        two = right(same.use(e), one)
        return le_le(two, high.use(e))
    return prove(axes, le(fe(), cb() + ca()), combine0)


def union(c0, per_y):
    y, c, z, m, n, Y, t, u, ue, ut, fe, ef, budget = [c0[k] for k in
        'y c z m n Y t u ue ut fe ef budget'.split()]
    Z, O = W.Z, W.O
    err = c0['err']

    def union_bit(k):
        return u(k, c, z)

    def zero(e):
        return value(e, union_bit(Z), get_empty(seen(Z, c, z), V(574)))
    first = integrate(prove([c, z], eq(union_bit(Z), Z), zero), z, [(ue, {t: Z})])
    initial = integrate(first, c, [(ut, {t: Z})])

    def advance(e):
        prev, new = union_bit(y), union_bit(suc(y))
        ev = err(y, c, z)
        total = e(prev + ev)

        def yes(hit):
            v = V(574)

            def got(lv, bit):
                def before(lt):
                    prevhit = give(seen(y, c, z), v, lt, bit)
                    return left(value(e, prev, prevhit), D.in_sum(e(prev), e(ev)))

                def now(eq):
                    raw = rw(eq, lambda u0: miss(u0, c, z), bit)
                    return left(value(e, ev, raw), right(pa(3, e(ev), e(prev)), D.in_sum(e(ev), e(prev))))
                return cases(use(at(D.last, v, y), lv), before(hyp(LT(v, y))), now(hyp(EQ(v, y))))
            return left(flip(value(e, new, hit)), get(hit, v, got))

        def no(out):
            return left(flip(value(e, new, out)), pa(5, total))
        return by_cases(seen(suc(y), c, z), yes, no)
    point = prove([y, c, z], le(union_bit(suc(y)), union_bit(y) + err(y, c, z)), advance)
    line = integrate(point, z, [(ue, {t: suc(y)}), (ue, {t: y}), fe])
    step0 = integrate(line, c, [(ut, {t: suc(y)}), (ut, {t: y}), ef])

    def total(t0):
        return ut(None, {t: t0})

    def start(e):
        return same_le(as_eq(initial.use(e), e(total(Z)), e(num(Z) * budget)))

    def step(e, old):
        both0 = plus_bounds(old, per_y.use(e))
        return P.adjust(le_le(step0.use(e), both0), e(total(suc(y))), e(num(suc(y)) * budget))
    return at_end(rolling([], y, Y, le(total(y), num(y) * budget), start, step), y, Y)


def theorem(integrator=None):
    n, m, Y, H0, D0, y, c, z, r, t, k, j = vs(550, 12)
    Z, O = W.Z, W.O
    S.limits.update({y: Y, c: n, z: m, r: m, t: suc(Y), k: suc(m), j: suc(n)})
    nn, mm, hh, d = map(num, [n, m, H0, D0])
    budget = (N(4) + twofold(hh)) * d.sq() * mm
    margin = assume('margin', LT(mul(Y, mul(add(twice(twice(O)), twice(H0)), mul(D0, D0))), n))
    pm = assume('nonempty sample', LT(Z, m))
    b = atom('bad', 2)
    a = atom('rivals', 3)
    err = atom('miss', 3)
    f = atom('charge', 4)
    u = atom('union', 3)
    cb = Scan('curves', r, [y], b(y, r))
    ac = Scan('per curve', c, [y, r], a(y, r, c))
    ca = Scan('per parameter', r, [y, c], a(y, r, c))
    total_a = Scan('all per curve', r, [y], ac())
    total_c = Scan('all per parameter', c, [y], ca())
    change_a = Scan('competitor rectangle', r, [y, j], ac(j))
    row = Scan('row', r, [y, c, z], f(y, c, z, r))
    col = Scan('column', z, [y, c, r], f(y, c, z, r))
    rc = Scan('rows', z, [y, c], row())
    cc = Scan('columns', r, [y, c], col())
    rect = Scan('charge rectangle', z, [y, c, k], row(k))
    fe = Scan('point errors', z, [y, c], err(y, c, z))
    ef = Scan('all errors', c, [y], fe())
    ue = Scan('point union', z, [t, c], u(t, c, z))
    ut = Scan('all unions', c, [t], ue())
    if integrator:
        fail, comp = integrator(locals())
    else:
        fail = given('failure bound', [y], le(nn * cb(), twofold(twofold(d.sq() * mm))))
        comp = given('competitor bound', [y, r], le(ac(), twofold(hh * d.sq())))

    def guard(xs, p):
        return bounded_all(guards(xs), p)
    z0 = V(575)
    covered = assume('charge exists', guard([y, c, z], IF(miss(y, c, z), Bex(V(570), m, send(y, c, z, V(570))))))
    inside = assume('charge correct', guard([y, c, z, r], IF(send(y, c, z, r), OR(bad(y, r), rivals(y, r, c)))))
    unique = assume('no charge used twice', guard([y, c, r], Ball(z0, m, Ball(z, m,
           chain(send(y, c, z0, r), send(y, c, z, r), EQ(z0, z))))))
    first = integrate(charge(locals()), c, [ef, total_c])
    second = integrate(comp, r, [total_a])
    same = switch([y], r, c, ca, total_c, ac, total_a, change_a, j)

    def bound(e):
        right0 = left(same.use(e), second.use(e))
        result = le_le(first.use(e), plus_bounds(fail.use(e), right0))
        return P.adjust(result, e(ef()), e(budget))
    per_y = prove([y], le(ef(), budget), bound)
    high = union(locals(), per_y)
    target = Bex(c, n, Bex(z, m, -seen(Y, c, z)))
    missing = hyp(-target)

    def all_(e):
        hyp0 = hyp(-seen(Y, c, z))
        ex = intro_exists(target, [(c, e.bound(c, n)), (z, e.bound(z, m))], hyp0)
        return value(e, u(Y, c, z), prove_by_contra(hyp0.f, ex, missing))
    all0 = prove([c, z], eq(u(Y, c, z), O), all_)
    all1 = integrate(all0, z, [(ue, {t: Y})])
    all2 = integrate(all1, c, [(ut, {t: Y})])

    def size(e):
        eqn = as_eq(all2.use(e), e(ut(None, {t: Y})), mul(n, m))
        return left(eqn, high.use(e))
    full = prove([], le(mul(n, m), num(Y) * budget), size)
    strict = D.mul_lt(margin, pm)
    impossible = P.adjust(full.pr, mul(n, m), D.data(strict)[0])
    return prove_by_contra(missing.f, strict, impossible)


if __name__ == '__main__':
    init_anchor(sys.argv[1])
    W.finish(close(vs(550, 5), theorem()))
