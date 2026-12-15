"""Use the arithmetic height itself as the common size bound."""
from sized import *


def prove(multi):
    h, b, u, r, n, J, p, m = vs(2210, 8)
    q = suc(p)
    g, code, roof = vs(2151, 3)
    args = [h, b, u, r, n, J]
    other = [m, g, code, roof] if multi else []
    src = at(reuse.copy('sized' if multi else 'small_design'), *args, p, *other)
    hs, out = guards_of(src)
    if not multi:
        m = J
    big = hyp(LT(W.O, h))
    pos = lt_trans(pa(6), big)
    one = pa(15, h)
    width = pos
    for _ in range(11):
        one = le_le(one, D.factor(width, D.data(width)[1]))
        width = span.pos2(width)

    @cache
    def insert(f, x):
        if f == q:
            return x
        if not W.masks[abs(f)] & W.masks[p]:
            return f
        if f < 0:
            return -insert(-f, x)
        op, *fields = W.expr[f]
        assert op != 'v'
        return W.syntax(op, *(insert(t, x) for t in fields))
    assumptions = [*hs[:4], big.f, hs[7], LE(n, h), hs[9], LE(m, h)]
    if multi:
        assumptions += [hs[11], *map(lambda g: insert(g, h), hs[12:])]

    def consume(lp, eq):
        e = trans(pa(3, p, W.O), eq)
        sub = out
        for j, f in enumerate(hs):
            if j == 4:
                proof = pos
            elif j == 5:
                proof = left(flip(e), one)
            else:
                proof = rw(flip(e), lambda y: insert(f, y), hyp(insert(f, h))) if f != insert(f, h) else hyp(f)
            sub = cut(proof, sub)
        return rw(e, lambda y: insert(out.f, y), sub)
    formula = IF(big.f, Bex(p, suc(h), EQ(add(W.O, p), h)))
    result = get(use(fact(formula, line('pa', 4, W.O, h, p)), big), p, consume)
    return gens([*args, *other], intros(assumptions, result))


if __name__ == '__main__':
    span.start(sys.argv[1])
    W.finish(prove(False))
