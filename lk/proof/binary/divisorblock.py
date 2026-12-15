"""A prime multiplication adds precisely one translated block of mask positions, possibly outside the counted range."""
from columns import *


def prove():
    mod = GainDomain()
    p, e, g, h, m, f, d, i, r, k, u = vv(2935, 11)
    j = V(2934)
    Z, O = W.Z, W.O
    pm, hp, ep, pg, step = map(hyp, [LT(Z, m), irreducible(p), lead(p, e), LT(Z, g), polymul(p, h, g)])
    de, le, hi = split(ep, 3)
    gain, identify, same = split(law(mod.gain, p, g, h, hp, pg, step), 3)
    ph = proj(law(mod.new, p, g, h, hp, pg, step), 0)
    c = mod.calc()
    hg = c.finish(divide_on(mod, c, h, p, g, trans(c.law('*c', h, p), c.match(M(p, h), g, step)), ph))

    def mark0(t):
        return mark(m, t, j)

    def row(f):
        return difference(width(m), m, offset(m, f), lambda j: mark(m, g, j), lambda j: mark(m, h, j), lambda i: mask(e, i))
    target = Bex(f, suc(g), AND(primary(f, p), row(f)))

    def old(ld, li, data):
        law0, tag, dh = split(data, 3)
        dg = mod.via(d, h, g, pg, dh, hg)
        return intro_exists(mark0(g), [(d, ld), (i, li)], pack(law0, tag, dg))
    keep = intro(mark0(h), wrap_ex(hyp(mark0(h)), [d, i], old))

    def chosen(lf, gf):
        primary0, newf = split(gf)
        claim = placed(m, offset(m, f), lambda a: mask(e, a), j)
        delta = AND(mark0(g), -mark0(h))
        yes, no = split(hyp(delta))

        def find(ld, li, record):
            eq0, tag, dg = split(record, 3)
            dh = hyp(divides(d, h))
            err = intro_exists(mark0(h), [(d, ld), (i, li)], pack(eq0, tag, dh))
            newd = pair(dg, prove_by_contra(dh.f, err, no))

            def named(_, group):
                dr, di, cap = split(group, 3)
                unique = law(same, d, r, f, p, dr, newd, primary0, newf)
                name = law(identify, d, r, dr, newd)
                small = prove_by_contra(LE(e, i), le_lt(right(name, cap), hi), plus_bounds(hyp(LE(e, i)), hyp(LE(e, i))))
                eq1 = rw(unique, lambda a: EQ(j, slot(m, a, i)), eq0)
                return give(claim, i, li, pack(eq1, di, small))
            return get(tag, r, named)
        forward = wrap_ex(yes, [d, i], find)
        lj = hyp(LT(j, width(m)))

        def build(li, record):
            eq0, test = split(record)
            di, small = split(test)
            present = le_lt(right(flip(eq0), D.in_sum(offset(m, f), i)), lj)
            limit = prove_by_contra(LE(twice(m), f), present, past(m, f, pm, hyp(LE(twice(m), f))))
            pf = mod.own(f, p, primary0)
            plim = mod.below(p, f, nonzero(split(primary0, 3)[1]), pf)[1]
            cap = le_le(spacing(i, e, di, de, small), le)
            tag = give(label(f, i), p, under(plim), pack(primary0, di, cap))
            pos = intro_exists(mark0(g), [(f, limit), (i, li)], pack(eq0, tag, proj(newf, 0)))

            def clash(_, lk, data):
                eq2, _, dh = split(data, 3)
                fix, _ = same_slot(m, pm, j, f, i, li, eq0, d, k, lk, eq2)
                return rw(flip(fix), lambda a: divides(a, h), dh)
            neg = prove_by_contra(mark0(h), wrap_ex(hyp(mark0(h)), [d, k], clash), proj(newf, 1))
            return pair(pos, neg)
        reverse = get(hyp(claim), i, build)
        conclusion = intro_all([(j, width(m))], pair(keep, equiv(delta, claim, forward, reverse)))
        return give(target, f, lf, pair(primary0, conclusion))
    block = gens([m, p, e, g, h], intros([pm.f, hp.f, ep.f, pg.f, step.f], get(gain, f, chosen)))

    def empty(_, li, record):
        _, tag, unit = split(record, 3)
        limit = mod.below(d, O, pa(6), unit)[1]
        return get(tag, r, lambda _, test: split(proj(test, 0), 3)[1]), limit

    def false0(ld, li, record):
        large, small = empty(ld, li, record)
        return absurd(large, small, -EQ(O, O))
    none = prove_by_contra(mark0(O), refl(O), wrap_ex(hyp(mark0(O)), [d, i], false0))
    return mod.finish(pair(gens([m, j], none), block))


if __name__ == '__main__':
    main(prove)
