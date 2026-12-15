"""No nonzero code in the lift range is divisible by every polynomial in the indicated degree band."""
from exceptionmass import *


def rank_frame(q, s, J, Q):
    m = power(q, 8)
    return [*full_frame(m), *base_laws(q, s, J, Q), LE(num(16), q)]


def covers(m, g):
    f = V(3092)
    return Ball(f, twice(m), IF(LE(m, f), divides(f, g)))


class CoverDomain(MatrixDomain):
    def __init__(self):
        super().__init__()
        self.mass = self.prior('exceptionmass')


def prove():
    mod = CoverDomain()
    q, s, J, Q, g, d, i, u, v = vv(3093, 9)
    j = V(471)
    m = power(q, 8)
    n = width(m)
    N = lift_size(Q, floor_size(q))
    hs = rank_frame(q, s, J, Q)
    strict = law(mod.strict, *CT.frm, q, s, J, Q, *map(hyp, [*frame(m), *hs[-6:]]))
    heavy = law(mod.mass, *CT.frm, m, *map(hyp, full_frame(m)))
    lg, h0 = hyp(LT(g, N)), hyp(covers(m, g))
    extra = lambda j: exceptional(m, j)

    def marked(ld, li, proof):
        address, tag, top = split(proof, 3)
        return intro_exists(mark(m, g, j), [(d, ld), (i, li)], pack(address, tag, law(h0, d, ld, top)))
    inside = wrap_ex(hyp(extra(j)), [d, i], marked)
    source = CT.Count(n, extra)
    target = CT.Count(n, lambda j: mark(m, g, j))
    sub = CT.sum_bound(n, [source, target], intro_all([(j, n)], intro(extra(j), inside)))

    def count(lu, left0, lv, right0):
        pg = hyp(LT(W.Z, g))
        low = law(heavy, u, lu, left0)
        high = law(strict, g, lg, v, lv, pg, right0)
        both = law(sub, u, lu, v, lv, left0, right0)
        return absurd(high, le_le(low, both), EQ(g, W.Z))
    fail = get(at(source.exists, n), u, lambda *args: get(at(target.exists, n), v, lambda *rest: count(*args, *rest)))
    done = caseZero(g, flip, lambda p: fail)
    return mod.finish(gens([*CT.frm, q, s, J, Q], intros(hs, intro_all([(g, N)], intro(h0.f, done)))))


if __name__ == '__main__':
    run(prove)
