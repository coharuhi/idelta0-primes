"""Feed the two budgets to the designs. Only arithmetic parameters remain."""
from budgets import *
import budgets as F


def prove():
    F.init_vars()
    h, B, U, m = F.pars
    x, p, q, y, g, J, N = F.x, F.p, F.q, F.y, F.g, F.J, F.N
    a = V(2420)
    n = rows(J)
    r = mul(n, y)
    base = apply(at(reuse.copy('budgets'), *F.pars, x, p), *F.hs)
    multi = at(reuse.copy('multiple'), *F.pars, n, J, F.block, g)
    later = at(reuse.copy('small_design'), *F.pars, a, J, p)
    *frame, hx, high, bigq, dyq, top = F.hs
    pa0 = hyp(LT(F.Z, a))
    aq = hyp(LE(a, q))

    def take(ly, lg, lJ, data):
        dy, sy, sz, seqn, jp, jx, pn, nx, ny, pm, mx, huge, hq = split(data, 13)
        big = lt_le(huge, high)
        ph = lt_trans(pa(6), big)
        jh = le_le(jx, high)
        jg = D.from_succ(J, mul(F.block, g), lJ)
        gh = le_le(D.from_succ(g, y, lg), le_le(D.from_succ(y, x, ly), high))
        hh = lt_le(L(pa(10, h), D.mul_l(ph, big)), D.factor(span.pos2(ph), up(h, 1)))
        bound = le_lt(le_le(ny, high), hh)
        code = V(2421)

        def use_code(lw, tape):
            return apply(at(multi, code, r), *frame, big, pn, le_le(nx, high), pm, le_le(mx, high),
                   jh, gh, jg, lw, *split(tape, 3), bound)
        early = get(seqn, code, use_code)
        other = apply(later, *frame, ph, hq, bigq, pa0, aq, jp,
                    le_le(jx, hyp(LE(x, q))), jh)
        result = pack(dy, sz, jp, jx, nx, ny, early, other)
        ret = give(Bex(J, suc(x), result.f), J, D.bounded_succ(jx), result)
        return give(Bex(y, suc(x), ret.f), y, ly, ret)
    out = wrap_ex(base, [y, g, J], take)
    return gens([*F.pars, x, p, a], intros([*F.require, LE(x, q), pa0.f, aq.f], out))


if __name__ == '__main__':
    init3(sys.argv[1])
    W.finish(prove())
