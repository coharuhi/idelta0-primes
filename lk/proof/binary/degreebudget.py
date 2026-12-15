"""One induction invariant for exact short counts and the upper bound on long polynomials.

If k is the leading mask of g and k*b=A, charge F(g)+L(b) to the
number of doublings used to reach A. L(b) counts dyadic i<m with i<b.
"""
from gaincount import *


def claims(m, a):
    k, b, g, u, v = vv(3010, 5)
    idx = [(k, suc(a)), (b, suc(a)), (g, twice(k)), (u, CT.bound(width(m))), (v, CT.bound(m))]
    fs = [lead(g, k), dy(b), EQ(mul(k, b), a), items(m, g, u), masks(m, b, v)]
    return idx, fs


def charge(m, a, t):
    idx, fs = claims(m, a)
    u, v = V(3013), V(3014)
    return every(idx, fs, AND(LE(add(u, v), t), IF(LE(a, m), EQ(add(u, v), t))))


def scaled(idx, fs, p):
    return intro_all(idx, intros(fs, p))


def amount(m, a, t, x, y):
    return AND(LE(add(x, y), t), IF(LE(a, m), EQ(add(x, y), t)))


def bound_at(m, old, a, k, b, g, u, v, hg, db, e, lu, lv, fu, fv):
    pk = proj(proj(hg, 0), 0)
    lk = right(e, right(pa(12, b, k), D.factor(proj(db, 0), k)))
    lb = right(e, D.factor(pk, b))
    return law(old, k, under(lk), b, under(lb), g, split(hg, 3)[2], u, lu, v, lv, hg, db, e, fu, fv)


def prove():
    mod = CountDomain()
    costs = mod.prior('gaincount')
    O, Z = W.O, W.Z
    m, a, t, c, p, h, e, x, y, z, s = vv(3020, 11)
    k, b, g, u, v = vv(3010, 5)
    hs = frame(m)
    avail, unit, inc = split(law(costs, *CT.frm, m, *map(hyp, hs)), 3)
    present, empty, grow = split(law(previous('maskstep'), *CT.frm, m, *map(hyp, hs)), 3)

    def read_bound(idx):
        return [hyp(LT(i, n)) for i, n in idx]

    def finish(base, small, proof):
        if base:
            return pair(same_le(proof), intro(small.f, proof))
        return pair(proof[0], intro(small.f, proof[1]))
    idx, fs = claims(m, O)
    lk, lb, lg, lu, lv = read_bound(idx)
    hg, db, _, fu, fv = map(hyp, fs)
    dk, kg, hi = split(hg, 3)
    one_k = D.anti(last_le(lk), use(pa(7, k), proj(dk, 0)))
    one_b = D.anti(last_le(lb), use(pa(7, b), proj(db, 0)))
    one_g = D.anti(D.from_succ(g, O, H(lift(one_k, twice), hi)), D.left(one_k, kg))
    zu = law(unit, u, lu, rw(one_g, lambda w: items(m, w, u), fu))
    zv = law(empty, v, lv, rw(one_b, lambda w: masks(m, w, v), fv))
    zero = trans(P.both(zu, zv, add), pa(1, Z))
    initial = scaled(idx, fs, finish(True, hyp(LE(O, m)), zero))
    da, old = hyp(dy(a)), hyp(charge(m, a, t))
    pa0 = proj(da, 0)
    top = twice(a)
    narrow = hyp(LE(top, m))
    limit = le_le(D.in_sum(a, a), narrow)
    idx, fs = claims(m, top)
    lk, lb, lg, lu, lv = read_bound(idx)
    hg, db, product, fu, fv = map(hyp, fs)
    dk, kg, high = split(hg, 3)

    def advance_ratio(r, dr, le, w, lw, fr, b0, v, lv, fv, fix):
        # If b0=2r, the cost of the new mask is at most one more.
        read = rw(flip(fix), lambda w: masks(m, w, v), fv)
        h0 = law(grow, r, dr, v, lv, w, lw, read, fr)
        small = lt_le(add_pos_left(r, proj(dr, 0)), le_le(plus_bounds(le, le), narrow))
        return proj(h0, 0), use(proj(h0, 1), small)

    def split_mask(fix, dc):
        eq0 = Y.eq_twice(combine(flip(pa(14, k, c, c)), lift(fix, lambda i: mul(k, i)), product))
        le = right(eq0, D.factor(proj(dk, 0), c))

        def previous_value(lw, fc):
            prior, exact = split(bound_at(m, old, a, k, c, g, u, z, hg, dc, eq0, lu, lw, fu, fc))
            diff, equal = advance_ratio(c, dc, le, z, lw, fc, b, v, lv, fv, fix)
            total = le_le(D.plus_l(u, diff), D.left(pa(2, u, z, O), D.add_r(prior, O)))
            last = combine(lift(equal, lambda t: add(u, t)), flip(pa(2, u, z, O)), lift(use(exact, limit), suc))
            return pair(total, intro(narrow.f, last))
        return get(at(present, c), z, previous_value)

    def split_polynomial(eb):
        kk = combine(flip(pa(10, k)), lift(eb, lambda t: mul(k, t)), product)
        large = lt_le(le_lt(use(pa(7, a), pa0), add_pos_left(a, pa0)), D.left(kk, kg))
        zero = law(empty, v, lv, rw(flip(eb), lambda t: masks(m, t, v), fv))
        pg = nonzero(large)

        def prime(_, data):
            hp, pg0 = split(data)

            def divide(_, step):
                ph = mod.product_facts(p, h, g, step, pg)[1]

                def first(_, ep):
                    de, _, eu = split(ep, 3)
                    es = hyp(EQ(O, e))
                    small = D.from_succ(p, O, H(lift(flip(es), twice), eu))
                    impossible = prove_by_contra(es.f, proj(hp, 0), small)

                    def half(e0, dc):
                        def second(_, hx):
                            whole = law(mod.product, p, h, g, e, x, ep, hx, step)
                            match = law(mod.laws(g, k, hg)[3], mul(e, x), whole)
                            align = Y.eq_twice(combine(flip(pa(14, x, c, c)), lift(e0, lambda t: mul(x, t)),
                                       pa(12, x, e), flip(match), kk))
                            le = right(align, D.factor(proj(proj(hx, 0), 0), c))

                            def sums(ls, values):
                                ly, lz, ls0 = ls
                                fh, fc, fe = values
                                before, exact = split(bound_at(m, old, a, x, c, h, y, z, hx, dc, align, ly, lz, fh, fc))
                                diff, equal = advance_ratio(c, dc, le, z, lz, fc, e, s, ls0, fe, e0)
                                step_cost, step_equal = split(law(inc, p, e, g, h, hp, ep, pg, step, u, lu, y, ly, s, ls0, fu, fh, fe))
                                zero0 = trans(lift(zero, lambda t: add(u, t)), pa(1, u))
                                upper0 = le_le(step_cost, D.plus_l(y, diff))
                                upper0 = le_le(D.left(flip(zero0), upper0), D.left(pa(2, y, z, O), D.add_r(before, O)))
                                clipped = le_le(same_le(kk), narrow)
                                short = lt_le(high, plus_bounds(clipped, clipped))
                                final = combine(zero0, use(step_equal, short), lift(equal, lambda t: add(y, t)),
                                              flip(pa(2, y, z, O)), lift(use(exact, limit), suc))
                                return pair(upper0, intro(narrow.f, final))
                            return choose_all([(y, at(avail, h)), (z, at(present, c)), (s, at(present, e))], sums)
                        return get(law(mod.find, h, ph), x, second)
                    goal = amount(m, top, suc(t), u, v)
                    return half_or_one(e, de, c, lambda ee: absurd(ee, impossible, goal), half)
                return get(law(mod.find, p, nonzero(proj(hp, 0))), e, first)
            return get(pg0, h, divide)
        return get(law(mod.choose_prime, g, large), p, prime)
    result = half_or_one(b, db, c, split_polynomial, split_mask)
    rule = gens([a, t], intros([da.f, old.f], scaled(idx, fs, result)))
    return mod.finish(gens([*CT.frm, m], intros(hs, pair(initial, rule))))


if __name__ == '__main__':
    run(prove)
