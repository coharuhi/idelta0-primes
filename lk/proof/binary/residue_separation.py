"""At the lifted rank, the simultaneous remainders determine a binary polynomial code."""
from divisorcover import *
from residue import rem, reduced
from advance_rank import mult


def agree(m, x, y):
    f, r = vv(3137, 2)
    return Ball(f, twice(m), IF(LE(m, f), Bex(r, m, AND(rem(f, x, r), rem(f, y, r)))))


class SeparationDomain(CoverDomain):
    def __init__(self):
        super().__init__()
        self.nocover = self.prior('divisorcover')
        self.residues = self.prior('residue')


def lift_dy(q, Q, dq, dQ):
    prod = Y.products()
    three = mult(prod, dq, grow_dy(prod, dq, 1))
    twelve = grow_dy(prod, three, 2)
    fourteenth = mult(prod, grow_dy(prod, dq, 1), twelve)
    return mult(prod, mult(prod, fourteenth, dQ), grow_dy(prod, dQ, 16))


def prove():
    mod = SeparationDomain()
    q, s, J, Q, x, y, f, r = vv(3140, 8)
    m = power(q, 8)
    N = lift_size(Q, floor_size(q))
    hs = rank_frame(q, s, J, Q)
    data = list(map(hyp, hs))
    nocover = law(mod.nocover, *CT.frm, q, s, J, Q, *data)
    dn = lift_dy(q, Q, data[-4], proj(data[-3], 0))
    c = mod.calc(3200)
    z = X(x, y)
    g = c.val(z)
    small = apply(mod.sumlaws(c, x, y, N)[0], dn, hyp(LT(x, N)), hyp(LT(y, N)))
    common = hyp(agree(m, x, y))
    f = V(3092)
    lf = hyp(LT(f, twice(m)))
    ge = hyp(LE(m, f))
    hf = pack(hyp(dy(m)), ge, lf)
    same = split(law(mod.residues, f, m, hf), 5)[2]

    def read(_, p):
        return law(same, x, y, g, r, *split(p), c.graph(z))
    fg = get(law(common, f, lf, ge), r, read)
    all_ = intro_all([(f, twice(m))], intro(ge.f, fg))
    zero = law(nocover, g, small, all_)
    equal = combine(c.eq(x, X(z, y)), c.add(zero, refl(y)), c.eq(X(W.Z, y), y))
    answer = intro_all([(x, N), (y, N)], intro(common.f, c.finish(equal)))
    return mod.finish(gens([*CT.frm, q, s, J, Q], intros(hs, pair(dn, answer))))


if __name__ == '__main__':
    run(prove)
