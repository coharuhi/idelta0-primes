"""The divisor-column count increases by at most the degree of p, with equality below the cutoff."""
from maskstep import *


class CountDomain(GainDomain):
    def __init__(self):
        super().__init__()
        self.empty, self.block = split(self.prior('divisorblock'))


def prove():
    mod = CountDomain()
    m, g, h, p, e, f, u, v, w = vv(2982, 9)
    O, Z = W.O, W.Z
    n = width(m)
    hs = frame(m)
    pm = hyp(hs[-1])
    hp, ep, pg, step = map(hyp, [irreducible(p), lead(p, e), LT(Z, g), polymul(p, h, g)])
    A = lambda j: mark(m, g, j)
    B = lambda j: mark(m, h, j)
    T = lambda i: mask(e, i)
    idx = [(u, CT.bound(n)), (v, CT.bound(n)), (w, CT.bound(m))]
    lu, lv, lw = [hyp(LT(x, b)) for x, b in idx]
    a, b, c = map(hyp, [items(m, g, u), items(m, h, v), masks(m, e, w)])

    def take(lf, gf):
        full, none = split(use(generic(A, B, T, n, m, offset(m, f)), proj(gf, 1)))

        def exact(lt):
            return law(full, fit(m, f, pm, lt), u, lu, v, lv, w, lw, a, b, c)

        def empty(ge):
            same = law(none, past(m, f, pm, ge), u, lu, v, lv, a, b)
            return left(flip(same), D.in_sum(v, w))
        cost = by_cases(LT(f, twice(m)), lambda lt: same_le(exact(lt)), empty)
        small = hyp(LT(g, twice(m)))
        match = exact(le_lt(last_le(lf), small))
        return pair(cost, intro(small.f, match))
    proof = get(law(mod.block, m, p, e, g, h, pm, hp, ep, pg, step), f, take)
    result = gens([p, e, g, h], intros([hp.f, ep.f, pg.f, step.f], intro_all(idx, intros([a.f, b.f, c.f], proof))))
    avail = gen(g, at(CT.Count(n, A).exists, n))
    zero = CT.zero(n, CT.Count(n, lambda j: mark(m, O, j)), intro_all([(V(471), n)], at(mod.empty, m, V(471))))
    return mod.finish(gens([*CT.frm, m], intros(hs, pack(avail, zero, result))))


if __name__ == '__main__':
    run(prove)
