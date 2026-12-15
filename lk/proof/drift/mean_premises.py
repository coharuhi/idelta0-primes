"""Supply the signed paths and the two scaled mean trees. Cancel the common denominator."""
from linear_coherence import *
from walk_supply import affine_laws


def drift_price(x, e):
    return mul(row(x), mul(add(num(88), mul(num(16), x)), e))


def near0(r, t, E):
    return AND(*[LE(mul(num(16), a), add(mul(num(16), b), E)) for a, b in [(r, t), (t, r)]])


def lazy_hs(x, u, c, e, r, t, D0, f, eps):
    n = row(x)
    return [*mean_hs(x, u, c, e, r, D0, f), *rules(n, u, c, e, t, mask_at, other_entry), LT(W.Z, D0),
            LT(r, suc(c)), LT(t, suc(c)), entry(n, W.Z, r), other_entry(n, W.Z, t)]


def mean_parameters():
    return vv(1660, 9)


def mean_at(theorem, x, u, c, e, D0):
    return at(theorem, *frame(), c, D0, x, u, mul(c, D0), mul(D0, e))


def lifted_trees(n, u, c, e, D0, r, lr, record, facts, after):
    cap, fee = mul(c, D0), mul(D0, e)

    def edit(x, v):
        tag, args = locate(x)
        if tag == 23 and len(args) == 2:
            return other_entry(*args, v)
        return R(x, v)
    old = expand.copy('affine_nodes', edit) if after else previous('affine_nodes')
    fit = same_le(trans(pa(1, mul(D0, c)), pa(12, D0, c)))
    pr = law(old, n, u, c, e, r, D0, W.Z, cap, fee, *facts, fit, pa(15, fee))
    T = scaled_tree(after, c, D0)
    full, step = affine_laws(n, u, cap, fee, T, pr)
    v = affine(D0, W.Z, r)
    lv = under(le_le(D.add_r(P.scale(D0, last_le(lr)), W.Z), fit))
    value = give(T(n, W.Z, v), r, lr, pair(record, refl(v)))
    return full, step, (v, lv), value


def prove(instance, coherence):
    setup_arrays()
    x, u, c, e, r, t, D0, f, eps = vs = mean_parameters()
    n = row(x)
    hs = lazy_hs(*vs)
    *given, pd, lr, lt, m0, m1 = map(hyp, hs)
    rows = law(coherence, *frame(), x, u, c, e, r, D0, f, *given[:-4])
    old = lifted_trees(n, u, c, e, D0, r, lr, m0, given[4:8], False)
    new = lifted_trees(n, u, c, e, D0, t, lt, m1, given[-4:], True)
    base = mean_at(instance, x, u, c, e, D0)
    for fact in [*given[:4], *split(rows, 16), *new[:2], *old[:2]]:
        distinguish(-W.expr[base.f][1], fact.f)
        base = use(base, fact)
    leaf = -W.expr[base.f][1]
    result = apply(many(use(base, hyp(leaf)), new[2], old[2]), new[3], old[3])
    target = near0(r, t, drift_price(x, e))

    def reduce(pr, f):
        g, h = W.expr[-f][2:0:-1]
        le = setup_normal()[1](pr, mul(D0, g), mul(D0, h))
        return cancel_times(pd, le)
    end = pair(*(reduce(v, f) for v, f in zip(split(result), parts(target, 2))))
    return gens([*frame(), *vs], intros([*hs, leaf], end))


if __name__ == '__main__':
    certify(prove)
