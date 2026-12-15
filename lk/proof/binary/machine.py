"""Install the quotient-ring transitions and the proved size bounds in the word evaluator."""
from residue_letter import *
from pairednodes import locate
from probes import assemble
import inst as expand


def machine(q, b, P0, a, w, s, t):
    K, D0 = rep(q, 16), rep(q, 13)
    return program(K, D0, clock_bound(K, b), P0, w, s, t, lambda l, x, y: symbol(rep(q, 3), a, l, x, y))


def frame_inputs(h, b, m):
    r = radix(h)
    B, U = rep(r, 20), rep(limit(b), 20)
    v = V(3638)
    return [LE(num(14), h), dy(r), LT(h, m), EQ(B, suc(m)), dy(B), Bex(v, suc(U), rank(B, m, h, v))]


def machine_laws(name, m, a):
    X, Y = vv(3770, 2)

    def replace(x, t):
        i, args = locate(x)
        if i == 221 and len(args) == 2:
            return symbol(X, Y, *args, t)
        return R(x, t)
    return at(gens([X, Y], expand.copy(name, replace)), m, a)


def prove():
    h, b, m, a = vv(3772, 4)
    q = radix(up(h))
    n = rep(q, 3)
    K, D0 = rep(q, 16), rep(q, 13)
    T = clock_bound(K, b)
    # First link the algebra. None of its lemmas is left in the output premise.
    transition = assemble(['adddegree', 'muldegree', 'factorbound', 'domainlaws', 'divisionpoly', 'uniqueqr', 'residue', 'channel', 'residue_letter'])
    hs = frame_inputs(h, b, m)
    facts = split(law(previous('wordplaces'), h, b, m, *map(hyp, hs)), 7)
    assert [p.f for p in facts] == frame(K, D0, T)
    init, one, step, single = split(law(machine_laws('program', n, a), K, D0, T, *facts), 4)
    available = split(law(machine_laws('transducer', n, a), K, D0, T, *facts), 4)[3]
    dq = rw(eq(twice(twice(radix(h))), q), dy, dbl(twice(radix(h)), dbl(radix(h), hyp(hs[1]))))
    dn = grow_dy(Y.products(), dq, 3)
    cap = grow_le(proj(mult(Y.products(), dn, dn), 0), 12)
    l, s, x, y = vv(3704, 4)
    ls = hyp(LT(s, K))
    full, unique = split(law(transition, K, n, a, l, s, dn, cap, ls))
    slots = [(l, num(16)), (s, K)]
    det = intro_all([*slots, (x, K), (y, K)], law(unique, x, hyp(LT(x, K)), y, hyp(LT(y, K))))
    all0 = intro_all(slots, get(full, x, lambda lx, r: give(Bex(x, K, symbol(n, a, l, s, x)), x, lx, r)))
    fit = le_le(setup_normal()[2](twice(W.O), q, P.scale(num(4), pa(5, h)), pa(5, num(6))), grow_le(proj(dq, 0), 13))
    out = pack(init, use(one, fit), step, use(single, det), use(available, all0))
    return gens([h, b, m], intros(hs, gen(a, out)))


if __name__ == '__main__':
    main(prove)
