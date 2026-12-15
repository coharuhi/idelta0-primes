"""Count bad multipliers for a fixed positive row difference."""
from anchor import *
import product as PP


def bad(n, B, d, s):
    k, r = vs(1970, 2)
    a = add(mul(d, s), n)
    return Bex(k, suc(a), Bex(r, twice(n), EQ(a, PP.write_pair(B, r, k))))


def build():
    n, B, d, s, k, r = vs(1960, 6)
    u, v, i, j = vs(1966, 4)
    home = Actual({'bad': lambda s: bad(n, B, d, s)})
    home.binder = lambda tab: 8
    S.limits[s] = B
    hit = atom('bad', 1)
    count = Scan('count', s, [], hit(s))
    pd = assume('positive', LT(W.Z, d))
    dn = assume('difference', LE(d, n))
    big = assume('range', LE(twice(n), B))
    pn = lt_le(pd, dn)
    pB = lt_le(twice_pos(pn), big)
    low = lt_le(add_pos_left(n, pn), big)
    C = add(twice(n), d)
    pc = lt_trans(twice_pos(pn), add_pos_left(twice(n), pd))

    def X(t):
        return add(mul(d, t), n)

    def div(t, a, b):
        return EQ(X(t), PP.write_pair(B, b, a))

    def score(y):
        return add(mul(d, y), n)

    def cap(a, b):
        return add(mul(a, C), b)

    def claim(y, a, b):
        return AND(LE(score(y), cap(a, b)), LE(score(y), cap(a, C)))

    def read(t, v):
        return count.table.graph([t], v)

    def state(t):
        result = Ball(k, suc(X(t)), Ball(r, B, IF(div(t, k, r), claim(u, k, r))))
        return Ball(u, home.B, IF(read(t, u), result))

    def compare(t, a, b, lb, e, c, y, ly, f):
        L = PP.Parts(X(t), B, pB, (b, a), (lb, None), e)
        R0 = PP.Parts(X(t), B, pB, (y, c), (ly, None), f)
        return L.same(R0)

    def start():
        env = Env([], [(count(W.Z), u)])
        zero = count.zero.use(env)
        h = hyp(div(W.Z, k, r))
        lo = hyp(LT(r, B))
        eq0 = P.identity_eq(X(W.Z), PP.write_pair(B, n, W.Z))
        e, _ = compare(W.Z, k, r, lo, h, W.Z, n, low, eq0)
        pay = P.link(lift(zero, score), P.identity_eq(score(W.Z), n))

        def into(a, b):
            return right(pa(3, b, mul(k, C)), le_le(a, D.in_sum(b, mul(k, C))))
        first = left(flip(pay), into(same_le(flip(e)), r))
        second = left(flip(pay), into(le_le(D.in_sum(n, n), D.in_sum(twice(n), d)), C))
        out = intro_all([(k, suc(X(W.Z))), (r, B)], intro(h.f, pair(first, second)))
        return intro_all([(u, home.B)], intro(read(W.Z, u), out))

    def advance(ls, prior):
        now = suc(s)
        new = hyp(div(now, k, r))
        lr = hyp(LT(r, B))
        env = Env([(s, B)], [(count(now), u)])
        old = env(count(s))
        tick = count.step.use(env)
        old0 = use(inst(prior, old, env.proof(count(s))[0]), env.proof(count(s))[1])

        def base(li, lj, eq0):
            before = use(many(old0, (i, li), (j, lj)), eq0)
            linear, top = split(before)

            def updated(on, flag):
                flag0 = value(env, hit(s), flag)
                adjust = combine(tick, lift(flag0, lambda y: add(old, y)))
                amount = d if on else W.Z
                pay = P.link(lift(adjust, score), P.identity_eq(score(add(old, W.O if on else W.Z)), add(score(old), amount)))

                def charge(bound):
                    return left(flip(pay), bound)

                def room():
                    if not on:
                        return left(flip(P.link(pay, pa(1, score(old)))), top)

                    def inspect(_, la, hit0):
                        a, b = vs(1972, 2)
                        sub, _ = compare(s, i, j, lj, eq0, a, b, lt_le(la, big), hit0)
                        return weak_lt(L(flip(sub), la))
                    small = wrap_ex(flag, vs(1972, 2), inspect)
                    return charge(P.adjust(D.add_r(le_le(linear, D.plus_l(mul(i, C), small)), d),
                               add(score(old), d), cap(i, C)))
                next_bound = room()

                def increase(less):
                    lift0 = right(pa(12, C, k), left(pa(12, C, suc(i)), D.times_l(pc, D.discard(i, k, less))))
                    raised = le_le(next_bound, P.adjust(lift0, cap(i, C), mul(k, C)))
                    return pair(le_le(raised, D.in_sum(mul(k, C), r)), le_le(raised, D.in_sum(mul(k, C), C)))

                def same(e):
                    # Remainder moves by exactly d when the quotient stays fixed.
                    next0 = P.link(flip(new), P.identity_eq(X(now), add(X(s), d)),
                         lift(eq0, lambda y: add(y, d)), lift(e, lambda a: add(PP.write_pair(B, j, a), d)),
                         pa(2, mul(B, k), j, d))
                    er = cancel_left(next0, r, add(j, d))
                    inc = pa(15, d) if on else pa(5, d)
                    result = charge(P.adjust(plus_bounds(linear, inc), add(score(old), amount), cap(i, add(j, d))))
                    result = right(lift(e, lambda a: cap(a, add(j, d))), result)
                    result = right(lift(flip(er), lambda a: cap(k, a)), result)
                    return pair(result, right(lift(e, lambda a: cap(a, C)), next_bound))

                def impossible(less):
                    lower = D.under(B, X(s), pB, i, j, lj, eq0)[0]
                    upper = D.under(B, X(now), pB, k, r, lr, new)[1]
                    rise = H(P.identity_eq(add(X(s), d), X(now)), add_pos_left(X(s), pd))
                    absurd0 = lt_le(lt_trans(rise, upper), le_le(D.times_l(pB, D.discard(k, i, less)), lower))
                    return absurd(absurd0, pa(15, X(s)), claim(u, k, r))
                return tri(i, k, increase, same, impossible)
            return by_cases(bad(n, B, d, s), lambda f: updated(True, f), lambda f: updated(False, f))
        out = wrap_ex(at(use(at(D.div, B), pB), X(s)), [i, j], base)
        out = env.finish(out)
        out = intro_all([(k, suc(X(now))), (r, B)], intro(new.f, out))
        return cut(ls, intro_all([(u, home.B)], intro(read(now, u), out)))
    I = IF(LT(s, suc(B)), state(s))
    initial = intro(LT(W.Z, suc(B)), start())
    ls = hyp(LT(suc(s), suc(B)))
    small = use(at(D.pred, s, B), ls)
    past = use(hyp(I), lt_trans(small, at(D.gt, B)))
    step = intro(ls.f, advance(small, past))
    whole = use(at(induction(s, I, initial, step), B), at(D.gt, B))
    reads = use(inst(whole, u, hyp(LT(u, home.B))), hyp(read(B, u)))
    kd = le_le(D.factor(pB, d), right(lift(pa(12, B, d), lambda x: add(x, n)), D.in_sum(mul(B, d), n)))
    result = use(many(reads, (d, D.bounded_succ(kd)), (n, low)), P.identity_eq(X(B), PP.write_pair(B, n, d)))
    out = cancel_times(pd, P.cancel(proj(result, 0), mul(d, u), mul(d, C), n))
    return close([n, B, d], intro_all([(u, home.B)], intro(read(B, u), out)))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(build())
