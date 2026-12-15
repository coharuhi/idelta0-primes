"""One marked column at the top, and a partial injection on every remaining column."""
from columns import *
from linearorder import every


def mrow(m, i, j):
    return mark(m, add(m, i), j)


def halfcode(y, t):
    return OR(EQ(y, twice(t)), EQ(y, suc(twice(t))))


def lowerrow(m, i, j):
    t = V(3042)
    return Bex(t, m, AND(halfcode(add(m, i), t), mark(m, t, j)))


def exceptional(m, j):
    f, i = vv(3043, 2)
    return Bex(f, twice(m), Bex(i, m, conj(EQ(j, slot(m, f, i)), label(f, i), LE(m, f))))


def side(m, f, t, i, x, odd):
    a = add(m, x)
    last = polyadd(twice(t), f, a) if odd else EQ(twice(t), a)
    return AND(EQ(add(m, i), make(t, odd)), last)


def assignment(m, j, i, x):
    f, r, t = vv(3045, 3)
    return Bex(f, m, Bex(r, m, Bex(t, m, AND(EQ(j, slot(m, f, r)),
            OR(side(m, f, t, i, x, False), side(m, f, t, i, x, True))))))


def lead_row(m, i, dm, li):
    return pack(dm, D.in_sum(m, i), D.add_l(m, li))


def half_unique(y, t, v, et, ev):
    def limits(e, t):
        def one(odd):
            w = make(t, odd)
            lo = D.in_sum(twice(t), W.O) if odd else pa(15, twice(t))
            hi = H(eq(suc(suc(twice(t))), twice(suc(t))), max0(w) if odd else lt_trans(max0(w), max0(suc(w))))
            h = flip(hyp(EQ(y, w)))
            return pair(right(h, lo), L(h, hi))
        return split(cases(e, one(False), one(True)))
    a, b = limits(et, t)
    c, d = limits(ev, v)

    def le(a, b, x, z):
        strict = le_lt(a, b)
        return D.from_succ(x, z, prove_by_contra(LE(suc(z), x), strict, plus_bounds(hyp(LE(suc(z), x)), hyp(LE(suc(z), x)))))
    return D.anti(le(a, d, t, v), le(c, b, v, t))


def select(p, q, odd):
    return either(q, p, True) if odd else either(p, q, False)


def half_in_row(m, i, t, odd, e, li):
    hi = L(e, D.add_l(m, li))
    low = D.in_sum(twice(t), W.O) if odd else pa(15, twice(t))
    return prove_by_contra(LE(m, t), le_lt(low, hi), plus_bounds(hyp(LE(m, t)), hyp(LE(m, t))))


def prove():
    mod = Domain()
    m, d, k, f, r, t, v, p, w, h = vv(3060, 10)
    Z, O = W.Z, W.O
    j = V(2662)
    x, y, a, i, b = V(471), V(472), V(505), V(503), V(514)
    dm = hyp(dy(m))
    pm = proj(dm, 0)
    flag = exceptional(m, j)

    def singleton(ld, lk, info):
        address, _, hi = split(info, 3)

        def unique(x):
            lx = hyp(LT(x, m))
            point = add(m, x)
            px = lt_le(pm, D.in_sum(m, x))

            def item(_, lr, data):
                e, _, hit = split(data, 3)
                fix, _ = same_slot(m, pm, j, f, r, lr, e, d, k, lk, address)
                known = rw(fix, lambda z: divides(z, point), hit)

                def factor(_, g):
                    c = mod.calc()
                    _, pw, _, _, _, smaller = mod_product(mod, c, d, w, point, g, px)

                    def big(high):
                        short = use(smaller, high)
                        # If the quotient is nonconstant, 2m <= point by the product law.
                        def first(_, hd):
                            def second(_, hw):
                                out = law(mod.product, d, w, point, m, h, hd, hw, g)
                                under0 = proj(proj(out, 1), 0)
                                step = D.discard(O, h, prove_by_contra(LE(h, O), high,
                                    D.from_succ(w, O, lt_le(split(hw, 3)[2], plus_bounds(hyp(LE(h, O)), hyp(LE(h, O)))))))
                                low = le_le(D.left(Y.by2(m), D.times_l(pm, step)), under0)
                                return absurd(D.add_l(m, lx), low, EQ(d, point))
                            return get(law(mod.find, w, pw), h, second)
                        return first(None, pack(dm, hi, ld))

                    def one(e):
                        return combine(flip(c.law('*1', d)), c.mul(refl(d), e), c.match(M(d, w), point, g))
                    return c.finish(with_le(use(pa(7, w), pw), big, one))
                return get(known, w, factor)
            return wrap_ex(hyp(mrow(m, x, j)), [f, r], item)
        same = cancel_left(trans(flip(unique(x)), unique(y)), x, y)
        return intro_all([(x, m), (y, m)], intros([mrow(m, x, j), mrow(m, y, j)], same))
    one = wrap_ex(hyp(flag), [d, k], singleton)

    def at_first(_, lr, lt, g):
        eq0, choice = split(g)

        def at_second(_, lk, lv, other):
            eq1, branch = split(other)
            fix, _ = same_slot(m, pm, j, f, r, lr, eq0, d, k, lk, eq1)

            def compare(odd, odd2):
                ha, ua = split(hyp(side(m, f, t, i, x, odd)))
                hb, ub = split(hyp(side(m, d, v, i, y, odd2)))
                first = select(ha if not odd else EQ(add(m, i), twice(t)), ha if odd else EQ(add(m, i), suc(twice(t))), odd)
                second = select(hb if not odd2 else EQ(add(m, i), twice(v)), hb if odd2 else EQ(add(m, i), suc(twice(v))), odd2)
                et = half_unique(add(m, i), t, v, first, second)
                if odd != odd2:
                    bad = combine(flip(ha), hb, lift(flip(et), lambda z: make(z, odd2)))
                    return reject(L(bad if not odd else flip(bad), max0(twice(t))), EQ(x, y))
                if not odd:
                    same = combine(flip(ua), lift(et, twice), ub)
                else:
                    g0 = rw(et, lambda a: polyadd(twice(a), f, add(m, x)), ua)
                    g1 = rw(fix, lambda b: polyadd(twice(v), b, add(m, x)), g0)
                    same = law(op(mod.ops, twice(v), d)[0][2], add(m, x), add(m, y), g1, ub)
                return cancel_left(same, x, y)
            return cases(choice, *[cases(branch, *[compare(a, b) for b in (False, True)]) for a in (False, True)])
        return wrap_ex(hyp(assignment(m, j, i, y)), [d, k, v], at_second)
    inj = wrap_ex(hyp(assignment(m, j, i, x)), [f, r, t], at_first)
    fiber = intro_all([(i, m), (x, m), (y, m)], intros([assignment(m, j, i, x), assignment(m, j, i, y)], inj))
    return mod.finish(gen(m, intro(dm.f, gen(j, pair(intro(flag, one), fiber)))))


def mod_product(mod, c, d, w, point, g, px):
    return split(short_multiple(mod, c, d, w, point, g, px), 6)


if __name__ == '__main__':
    main(prove)
