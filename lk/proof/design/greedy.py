"""From a pointwise weight update to the growth of the total."""
from anchor import *
from locate import guards_of, parts, expand
import collisions


def grow():
    n, B, T, K, H = vs(1960, 5)
    code, j, s, i, new, v, u, l = vs(1980, 8)
    home = Actual({'bad': lambda i, s: collisions.bad(n, B, suc(i), s)}, {'weights': T})
    home.binder = lambda tab: 12 if tab.name == 'base' else 14
    S.limits.update({i: n, s: B, code: None, j: None})
    wt = atom('weights', 3)
    hit = atom('bad', 2)
    mass = Scan('base', i, [code, j], wt(code, j, i))
    charge = Scan('cost', i, [code, j, s], wt(code, j, i) * hit(i, s))

    def plug(a, b):
        if b == W.Z:
            return R(a, b)
        num, args = parts(a)
        assert num == 0 and len(args) == 1
        return wt.graph([code, j, args[0]], b)
    frame = [home.real, home.big, home.H, home.B, home.U, home.m]
    rule = at(expand.copy('light', plug), *frame, n, B, T)
    hs, choice = guards_of(rule)
    assert len(hs) == 18
    g0 = V(1550)
    for idx, f in enumerate(hs):
        if 5 <= idx <= 7:
            src = [home.totals, home.limits, home.unique][idx - 5][wt]
            proof = gen(g0, at(src, code, j, g0))
        else:
            assert not W.masks[abs(f)] & (W.masks[code] | W.masks[j])
            proof = hyp(f) if f in S.conditions else assume('numeric', f)
        assert proof.f == f
        choice = cut(proof, choice)

    def total(z, a, y):
        return mass.table.graph([z, a, n], y)
    base = given('start', [i], eq(wt(W.Z, W.Z, i), W.O))
    prev = wt(code, j, i)
    next_ = wt(new, suc(j), i)
    f = le(next_, prev + prev * hit(i, s))
    each = Statement(guards([i]), f)
    select = assume('extend', Ball(code, K, Ball(j, H, Ball(s, B, Bex(new, K, each.f)))))
    pK = assume('nonempty', LT(W.Z, K))
    start = integrate(base, i, [(mass, {code: W.Z, j: W.Z})])
    agg = integrate(Rule(each, hyp(each.f)), i, [(mass, {code: new, j: suc(j)}), mass, charge])

    def begin(lv, read):
        env = Env([], [(mass(None, {code: W.Z, j: W.Z}), v)])
        return pair(read, as_eq(start.use(env), v, n))
    initial = get(at(home.totals[mass.table], W.Z, W.Z, n), v,
        lambda lv, g: give(Bex(v, home.B, AND(total(W.Z, W.Z, v), EQ(v, n))), v, lv, cut(g, cut(lv, begin(lv, g)))))
    credit = add(twice(n), n)
    claim = Bex(new, K, Bex(l, home.B, AND(total(new, suc(j), l),
                            LE(mul(B, l), mul(add(B, credit), v)))))
    lv = hyp(LT(v, home.B))
    read = hyp(total(code, j, v))
    cheap = use(inst(choice, v, lv), read)

    def entry(ls, lu, pair0):
        data, price = split(pair0)
        got = many(select, (code, hyp(LT(code, K))), (j, hyp(LT(j, H))), (s, ls))

        def with_code(ln, step):
            def with_mass(ll, made):
                env = Env([], [(mass(None, {code: new, j: suc(j)}), l), (mass(), v), (charge(), u)])
                upper = agg.use(env)
                for proof in [step, ll, made, lu, data, ls]:
                    upper = cut(proof, upper)
                final = le_le(P.scale(B, upper), P.adjust(plus_bounds(pa(15, mul(B, v)), price),
                        mul(B, add(v, u)), mul(add(B, credit), v)))
                return intro_exists(claim, [(new, ln), (l, ll)], pair(made, final))
            return get(at(home.totals[mass.table], new, suc(j), n), l, with_mass)
        return get(got, new, with_code)
    result = wrap_ex(cheap, [s, u], entry)
    out = intro_all([(code, K), (j, H), (v, home.B)], intro(read.f, result))
    return close([n, B, T, K, H], pair(initial, out))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(grow())
