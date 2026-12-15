"""One predecessor per symbol, uniqueness in both orientations, and the eight lazy edges."""
from geometry import *


def prove(edges):
    M = V(2034)
    dm = hyp(dy(M))
    all0 = law(edges, M, dm)
    B = num(16)
    l, u, y = vv(2944, 3)
    given = proj(at(all0, u), 1)

    def take(k, record):
        ex, _, sym = split(by_move(given, k), 3)

        def fill(ly, p):
            back = law(sym, y, p)
            fact = dispatch(l, k, record, back, lambda i: edge(i, M, y, u))
            return give(Bex(y, M, action(M, l, y, u)), y, ly, fact)
        return get(ex, y, fill)
    full = intro_all([(l, B), (u, M)], classify(l, take))
    l, y, u, v = vv(2991, 4)
    a, b = hyp(action(M, l, y, u)), hyp(action(M, l, y, v))
    ly, lu, lv = map(hyp, [LT(x, M) for x in (y, u, v)])
    unit, here = split(at(all0, y))

    def solve(k, record):
        _, one, sym = split(by_move(here, k), 3)
        old = use(by_move(a, k), record)
        other = use(by_move(b, k), record)
        return law(one, u, v, lu, lv, old, other)
    once = intro_all([(l, B), (y, M), (u, M), (v, M)], intros([a.f, b.f], classify(l, solve)))

    def named(k):
        code = numeric_case(k)
        label = k if k >= 8 else 0
        if not label:
            return dispatch(num(k), 0, code, unit, lambda i: edge(i, M, y, y))
        prior = hyp(edge(k, M, y, u))
        new = dispatch(num(k), k, code, prior, lambda i: edge(i, M, y, u))
        back = use(by_move(hyp(action(M, num(k), y, u)), k), code)
        return gen(u, equiv(prior.f, new.f, new, back))
    details = gen(y, pack(*(named(i) for i in range(16))))
    return gen(M, intro(dm.f, pack(full, once, details)))


if __name__ == '__main__':
    certify(prove)
