"""From leaf data and twelve root comparisons to a quantitative gap at the root."""
from walk_propagate import *
import walk_propagate as TR, point_gap as PG, reuse
from shifted_sign import elims
import point_walk as PW, emit_lk


def boot(path):
    init0(path)
    global n, u, k, y, l, r, a, b, d, v, s, t, Z, O, size, limits, ext, caps, errors, values, loss, den, margin, prices, M, delta, raw
    n, u, k, y, l, r, a, b, d, v, s, t = vv(3300, 12)
    Z, O = W.Z, W.O
    size, limits, ext, caps, errors, values = TR.size, TR.limits, TR.ext, TR.caps, TR.errors, TR.values
    raw = PG.inputs()
    M, delta = raw[-2:]
    den, margin = vv(1660, 2)
    prices = vv(1662, 12)
    loss = mul(den, (nat(delta) * (4 * nat(M) + 10 * nat(delta))).p)


def quantities():
    return PW.items()


def scaled_leaf():
    raw0 = at(reuse.copy('point_walk'), *PW.params())
    guards, baseline = elims(raw0, 4)
    items = quantities()
    vs = signedvalues(values)
    eqs = [hyp((actual - nat(den) * t).zero()) for actual, t in zip(vs, items)]
    weighted = [P.scale(numeral(abs(w)), same_le(flip(g) if w > 0 else g)) for w, g in zip(weights(), eqs)]
    _, _, derive = setup_normal([t for it in items for t in (it.p, it.m)])
    lhs = total(weighted_terms(values)) + nat(loss)
    general = derive(lhs.m, lhs.p, P.scale(den, baseline), *weighted)
    print('scalar transfer', W.proofs, flush=True)
    return guards, eqs, general


def atleaf():
    guards, eqs, proof = scaled_leaf()
    cells = inputs(Z, y, values)

    def sublaw(i):
        bs = [(r, limits[2 * i]) for r in values[2 * i:2 * i + 2]]
        return every(bs, cells[2 * i:2 * i + 2], eqs[i].f)
    entry = conj(*guards, *[sublaw(i) for i in range(size)])
    variables = [*raw[0][:-2], *vv(1302, 2)]
    for x in reversed(variables):
        entry = Bex(x, suc(margin), entry)
    supply = hyp(Ball(y, u, entry))
    ly = hyp(LT(y, u))

    def fill(*info):
        hs = split(info[-1], size + 4)
        out = proof
        for g in hs[:4]:
            out = cut(g, out)
        for i, term in enumerate(hs[4:]):
            js = [2 * i, 2 * i + 1]
            feed = many(term, *[(values[j], hyp(LT(values[j], limits[j]))) for j in js])
            inst0 = apply(feed, *[hyp(cells[j]) for j in js])
            assert inst0.f == eqs[i].f
            out = cut(inst0, out)
        return out
    derived = wrap_ex(inst(supply, y, ly), variables, fill)
    result = intro_all([(y, u), *zip(values, limits)], intros(cells, derived))
    return supply.f, result


def root_test(i, idx):
    # The first member of this ordered pair is bounded by the second plus the supplied price.
    ps = values[idx:idx + 4]
    first, second = signedvalues(ps)
    tests = [tree0(idx + t, n, Z, p) for t, p in enumerate(ps)]
    return every(list(zip(ps, limits[idx:idx + 4])), tests, (second + nat(prices[i]) - first).nonneg())


def root_end(comparison, all0, taxes, pos):
    budget = cost(loss, n, price(errors))
    bs = [(z, hyp(LT(z, b))) for z, b in zip(values, limits)]
    reads = list(map(hyp, inputs(n, Z, values)))
    current = apply(many(comparison, (Z, pos), *bs), *reads)
    data = []
    for i, pr in enumerate(taxes):
        idx = 6 + 4 * i
        row = apply(many(pr, *bs[idx:idx + 4]), *reads[idx:idx + 4])
        data.append(P.scale(numeral(weights()[idx // 2]), row))
    allowance = total(nat(mul(numeral(weights()[3 + 2 * i]), prices[i])) for i in range(12))
    center = hyp(every(list(zip(values[4:6], limits[4:6])), [p.f for p in reads[4:6]], EQ(*values[4:6])))
    eq = apply(many(center, *bs[4:6]), *reads[4:6])
    data.append(scale(1024, same_le(flip(eq))))
    want = total(weighted_terms(values[:4])) + nat(budget) + allowance
    _, _, derive = setup_normal([budget])
    result = derive(want.m, want.p, hyp(current.f), *[hyp(p.f) for p in data])
    print("root transfer", W.proofs, flush=True)
    for p in [current, *data]:
        result = cut(p, result)
    for idx in reversed(range(4, 2 * size)):
        source = many(all0[idx], (n, at(D.gt, n)), (Z, pos))
        result = get(source, values[idx], lambda lt, g: cut(lt, cut(g, result)))
    return intro(center.f, intro_all(list(zip(values[:4], limits[:4])), intros([p.f for p in reads[:4]], result)))


def prove():
    pos = hyp(LT(Z, u))
    source = at(reuse.copy('walk_propagate'), n, u, loss, *caps, *errors)
    hs, source = elims(source, 1 + 4 * size)
    pre, leaves = atleaf()
    step = use(source, leaves)
    print("leaves", W.proofs, flush=True)
    taxes = [hyp(root_test(i, 6 + 4 * i)) for i in range(12)]
    root = root_end(step, list(map(hyp, hs[1::2])), taxes, pos)
    pars = [n, u, den, margin, M, delta, *vv(1304, 2), *caps, *errors, *prices]
    return gens(pars, intros([pos.f, *hs, pre, *[p.f for p in taxes]], root))


if __name__ == '__main__':
    boot(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
