"""When a seed predicate is constant its full-interval rounded value is exact."""
from anchor import *
from rounded import floor_


def statement():
    N, c, k, l, a, u, v, w, p, q = vs(2260, 10)
    S.limits[k] = N
    home = Actual({'predicate': lambda z: R(z, W.Z)}, wide_sum=True)
    bit = atom('predicate', 1)
    mass = Scan('prefix', k, [], bit(k))
    Z, O, V = W.Z, W.O, home.B
    tab = mass.table
    unique = split(at(reuse.copy('rounded'), c), 4)[1]

    def read(s, y):
        return tab.graph([s], y)

    def rate(v):
        return Ball(p, V, IF(read(Z, p), Ball(q, V, IF(read(add(Z, N), q), floor_(c, p, q, N, v)))))
    pos = hyp(LT(Z, N))

    def derive(flag):
        all_ = hyp(Ball(k, N, R(k, Z) if flag else -R(k, Z)))

        def base(e):
            return mass.zero.use(e)

        def advance(e, old):
            chosen = inst(all_, k, e.bound(k, N))
            step = mass.step.use(e)
            inc = value(e, bit(k), chosen)
            plus = P.both(old, inc, add)
            raw = trans(step, plus)
            return raw if flag else trans(raw, pa(1, Z))
        end = at_end(rolling([], k, N, eq(mass(k), num(k if flag else Z)), base, advance), k, N)
        g = hyp(rate(v))
        desired = c if flag else Z

        def start(lp, here):
            def finish(lq, there):
                raw = use(inst(use(inst(g, p, lp), here), q, lq), rw(flip(smooth.zero_l(N)), lambda a: read(a, q), there))
                e = Env([], [(mass(Z), p), (mass(N), q)])
                raw = rw(mass.zero.use(e), lambda y: floor_(c, y, q, N, v), raw)
                raw = rw(end.use(e), lambda y: floor_(c, Z, y, N, v), raw)
                lo = add(mul(c, Z), mul(N, desired))
                eq0 = P.identity_eq(lo, mul(c, N if flag else Z))
                eq1 = lift(flip(D.succmul(N, desired)), lambda a: add(mul(c, Z), a))
                strict = D.add_l(mul(c, Z), D.add_l(mul(N, desired), pos))
                strict = D.L(lift(pa(1, mul(N, desired)), lambda a: add(mul(c, Z), a)), strict)
                exact = pair(same_le(eq0), D.L(eq0, D.H(eq1, strict)))
                law = apply(at(unique, Z, N if flag else Z, N, v, desired), pos, raw, exact)
                return cut(lp, cut(here, cut(lq, cut(there, law))))
            return get(at(home.totals[tab], N), q, finish)
        return intro(all_.f, gen(v, intro(g.f, get(at(home.totals[tab], Z), p, start))))
    return close([N, c], intro(pos.f, pair(derive(False), derive(True))))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(statement())
