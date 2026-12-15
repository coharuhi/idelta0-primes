"""Pad an initial segment of the walk to the same full alphabet at every time."""
from walk_recurrence import *


def event_word(p, r):
    return literal(219, [p, r], W.Z)


def low_word(p, j, F=event_word):
    r = V(2974)
    return Bex(r, p, AND(residue(p, j, r), F(p, r)))


def tiled0(n, j, F):
    u, d = V(735), V(220)
    return Bex(u, n, AND(Bex(d, suc(j), EQ(j, ap(n, d, u))), F(u)))


def divide_res(m, pm, x, r, callback, key=2975):
    k = V(key)

    def take(lk, lr, hit):
        return callback(lr, give(residue(m, x, r), k, lk, hit))
    return wrap_ex(at(use(at(D.div, m), pm), x), [k, r], take)


def prove():
    n, p, a, l, j, r, t, k, s, b, v, d, w = vv(2976, 13)
    B = num(16)
    U = mul(B, p)
    x = ap(B, j, l)
    eq, _, _ = setup_normal()

    def prior(p, r):
        return literal(221, [p, r], W.Z)

    def f(j):
        return low_word(p, j, prior)

    def g(j):
        return low_word(U, j)

    def mark(r):
        return event_word(U, ap(B, r, l))
    link = Ball(r, p, bothways(mark(r), prior(p, r)))
    hs = [LT(W.Z, p), LT(W.Z, n), EQ(mul(U, a), n), LT(l, B), link]
    pp, pn, period, ll, rule = map(hyp, hs)
    pb = at(D.zgt, num(15))
    pu = lt_le(pp, D.factor(pb, p))

    def choose0(m, pm, x, q, y, e):
        small = right(flip(e), le_le(D.factor(pm, q), D.in_sum(mul(m, q), y)))
        return give(residue(m, x, y), q, D.bounded_succ(small), e)

    def combine0(outer, inner, t, v):
        # x=n*d+t, t=U*b+v and U*a=n.
        def take(ld, ed, lb, eb):
            val = combine(ed, lift(flip(period), lambda n: ap(n, d, t)), lift(eb, lambda t: ap(mul(U, a), d, t)),
                        eq(ap(mul(U, a), d, ap(U, b, v)), ap(U, ap(a, d, b), v)))
            return choose0(U, pu, x, ap(a, d, b), v, val)
        return get(outer, d, lambda *ar: get(inner, b, lambda *bs: take(*ar, *bs)))

    def direct(lr, mod):
        idx = ap(B, r, l)
        high = lt_le(shift_bound(B, r, l, pb, ll)[1], P.scale(B, D.discard(r, p, lr)))

        def form(_, hit):
            val = trans(lift(hit, lambda y: ap(B, y, l)), eq(ap(B, ap(p, k, r), l), ap(U, k, idx)))
            return choose0(U, pu, x, k, idx, val)
        slot = get(mod, k, form)
        same = inst(rule, r, lr)
        raw = tiled0(n, x, g)

        def read(lt, data):
            outer, inside = split(data)

            def witness(lv, pair0):
                inner, yes = split(pair0)
                all0 = combine0(outer, inner, t, v)
                e = same_remainder(U, pu, x, idx, v, high, lv, slot, all0)
                right = rw(flip(e), lambda y: event_word(U, y), yes)
                return give(f(j), r, lr, pair(mod, use(proj(same, 0), right)))
            return get(inside, v, witness)
        fw = intro(raw, get(hyp(raw), t, read))

        def reverse(ls, info):
            rem, yes = split(info)
            e = same_remainder(p, pp, j, r, s, lr, ls, mod, rem)
            mark0 = use(proj(same, 1), rw(flip(e), lambda y: prior(p, y), yes))

            def tile(lk, lt, hit):
                outer = give(residue(n, x, t), k, lk, hit)

                def lift0(lv, inner):
                    whole = combine0(outer, inner, t, v)
                    ea = same_remainder(U, pu, x, idx, v, high, lv, slot, whole)
                    right = rw(ea, lambda y: event_word(U, y), mark0)
                    digit = give(g(t), v, lv, pair(inner, right))
                    mm = Bex(V(220), suc(x), EQ(x, ap(n, V(220), t)))
                    return give(raw, t, lt, pair(give(mm, k, lk, hit), digit))
                return divide_res(U, pu, t, v, lift0, 2989)
            return wrap_ex(at(use(at(D.div, n), pn), x), [k, t], tile)
        return pair(fw, intro(f(j), get(hyp(f(j)), s, reverse)))
    return gens([n, p, a, l], intros(hs, gen(j, divide_res(p, pp, j, r, direct))))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
