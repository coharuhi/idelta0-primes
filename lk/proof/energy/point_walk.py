"""Fuse the gap with a lazy step using one corrected potential per motion."""
from pieces import *
from large_normal import setup_normal
import point_gap as PG, reuse, emit_lk
from shifted_sign import elims


def extra():
    return pairvars(1302), pairvars(1304)  # next centered value, center displacement


def params():
    return [*PG.inputs()[0], *vv(1302, 4)]


def items():
    _, g, h, L, s, r, Dg, z, f, M, d = PG.inputs()
    Y, t = extra()
    # The third item uses its own tree whose root will be zero.
    tests = [g.sq(), Y.sq(), t * Y]
    for i in range(4):
        k = PG.channel(i)

        def shear(x, h, l):
            return PG.potential(x, h, l) - 32 * x.sq()
        tests.extend([shear(g, h[k], L[k]), shear(s[i], r[i], Dg[i])])
    for i in range(4):
        def flip0(x, z):
            return PG.signal(x, z) - 32 * x.sq()
        tests.extend([flip0(g, z[i]), flip0(f[i], -z[i])])
    tests.extend([total(r).sq(), total(Dg)])
    for i in range(2):
        tests.extend([h[i].sq(), L[i]])
    tests.extend([total(L) + total(w.sq() for w in z), total([*z, *h]).sq()])
    return tests


def weights():
    return [510, -512, -1024] + [v for k in [1] * 8 + [4, 2, 2, 10] for v in [k, -k]]


def charge():
    M, d = PG.inputs()[-2:]
    return nat(d) * (4 * nat(M) + 10 * nat(d))


def weighted():
    return total((w * s if w > 0 else -((-w) * s)) for w, s in zip(weights(), items())) + charge()


def prove():
    variables, g, h, L, s, r, Dg, z, f, M, d = PG.inputs()
    Y, t = extra()
    guards, prior = elims(at(reuse.copy('point_gap'), *variables), 3)
    ps = [*s, *f]
    left0 = 16 * (Y + t)
    right0 = 8 * g + total(ps)
    rel = hyp((left0 - right0).zero())
    _, adjust, derive = setup_normal()
    a, b = vv(1310, 2)
    raw = Signed(a, b).sq()
    lemma = gens([a, b], adjust(P.nonnegative(a, b), raw.m, raw.p))

    def sq(x):
        return at(lemma, x.p, x.m)

    def deduce(goal, *ps):
        return derive(goal.m, goal.p, *ps)

    def cauchy(ps):
        size = len(ps)
        l, r = ps[:size // 2], ps[size // 2:]
        use = [sq(total(l) - total(r))]
        if size > 2:
            use.extend(scale(2, cauchy(row)) for row in (l, r))
        return deduce(size * total(x.sq() for x in ps) - total(ps).sq(), *use)
    cs = cauchy(ps)
    print('eight neighbors', W.proofs, flush=True)
    fac = left0 + right0
    equality = deduce(right0.sq() - left0.sq(), P.scale(fac.p, same_le(rel)), P.scale(fac.m, same_le(flip(rel))))
    print('substitute step', W.proofs, flush=True)

    def energy(es):
        return total((g - u).sq() for u in es)
    change = total(v.sq() - g.sq() for v in ps)
    charge0 = 512 * g.sq() + 32 * change - 512 * Y.sq() - 1024 * (t * Y) - 16 * energy(s) - 2 * energy(f)
    step = deduce(charge0, scale(2, cs), scale(2, equality), scale(512, sq(t)), *[scale(14, sq(g - v)) for v in f])
    print('step', W.proofs, flush=True)
    # Match the identical scalar terms before expanding any of the lane squares.
    _, _, derive = setup_normal([v for t0 in [*items()[19:], *map(lambda a: a.sq(), [g, *ps]), energy(s), energy(f), Y.sq(), t * Y] for v in [t0.p, t0.m]])
    result = deduce(weighted(), prior, step)
    return gens(params(), intros([*guards, rel.f], result))


if __name__ == '__main__':
    sys.setrecursionlimit(30000)
    start(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
