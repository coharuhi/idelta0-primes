"""Install the concrete clock and eliminate the auxiliary path code after the two-sided estimate."""
from price_drift import *
from small_drift import *
from variance_sequence import period_equality


def actual_price(site):
    return full_price(site.q, drift_price(site.x, site.e))


def prove(price, codes, means):
    setup_arrays()
    fs = family_vars()
    site = PathSite(fs)
    hs = drift_guards(site)
    given, layout, depth = stage_data(site)
    dq = given[9]
    averages = proj(law(means, *fs, *map(hyp, site.site_hs()), site.words), 1)
    q = site.q
    B = rep(q, 13)
    x, y, d, r = vv(1100, 4)

    def score(p, v):
        return site.tree(p)(site.n, W.Z, v)

    def sample(d, v):
        return score(rep(d, 2), v)

    def edit(t, v):
        tag, args = locate(t)
        if tag == 297 and len(args) == 1:
            return sample(*args, v)
        return R(t, v)
    eta = drift_price(site.x, site.e)
    engine = at(expand.copy('dyadic_drift', edit), q, site.c, eta)
    idx = ran([x, y], suc(site.c))
    lx, ly = [p for val, p in slots0(idx)]
    one = rep(W.O, 2)
    small = left(flip(unit_power(2)), le_le(use(pa(7, q), proj(dq, 0)), grow_le(proj(dq, 0), 15)))
    data = split(inst(averages, one, under(small)), 6)
    terms = [score(one, t) for t in (x, y)]
    same = law(data[2], site.n, at(D.gt, site.n), W.Z, proj(layout[0], 0), x, lx, y, ly, *map(hyp, terms))
    initial = intro_all(idx, intros(terms, same))
    ld = hyp(LT(d, suc(B)))
    dd = hyp(dy(d))
    upper = hyp(LE(twice(d), B))
    have = proj(inst(averages, rep(d, 2), under(growth_le(last_le(ld), 2))), 0)
    goal = Bex(r, suc(site.c), sample(d, r))
    exists = get(have, r, lambda lr, vr: give(goal, r, lr, vr))
    bank = law(codes, *fs, *map(hyp, site.site_hs()))

    def at_table(table):
        proof = law(price, *fs, *bank_vars(), *map(hyp, hs), table)
        match = period_equality(d)
        room = left(flip(match), growth_le(upper, 2))
        part = law(proof, d, ld, dd, room)
        inputs = [sample(d, x), sample(twice(d), y)]
        last = rw(flip(match), lambda p: score(p, y), hyp(inputs[1]))
        local = law(part, x, lx, y, ly, hyp(inputs[0]), last)
        all0 = intro_all(idx, intros(inputs, local))
        step = intro_all([(d, suc(B))], intro(dd.f, pair(exists, intro(upper.f, all0))))
        distinguish(step.f, line_points(q, site.c, eta, sample))
        result = apply(engine, dq, initial, step)
        return rw(unit_power(2), lambda p: every(idx, [score(p, x), score(site.w, y)], near0(x, y, actual_price(site))), result)

    def forget(p, codes):
        if not codes:
            return at_table(p)
        return unpack(p, codes[0], lambda q: forget(q, codes[1:]))
    near = forget(bank, bank_vars())
    small = law(previous('small_drift'), q, site.x, site.w, given[8], depth)
    return gens(fs, intros(hs, pair(small, near)))


if __name__ == '__main__':
    certify(prove)
