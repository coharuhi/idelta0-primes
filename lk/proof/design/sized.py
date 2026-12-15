"""The ordinary arithmetic frame pays for every design sum and tape."""
from tight import *
from functools import cache


def build(multi):
    h, b, u, r, n, J, p, m = vs(2210, 8)
    q = suc(p)
    g, code, roof = vs(2151, 3)
    if not multi:
        m = J
    Q = add(twice(m), twice(twice(m)))
    size = span.up(q, 8)
    C.m = span.up(q, 6)
    L = span.up(q, 2)
    phys, frame, req = space(h, q, [b, u, r])
    _, big, cap, V, up, pre = phys
    big0 = proj(frame[2], 1)
    local0 = [proj(frame[0], 1), proj(frame[1], 0), big0, proj(frame[3], 0)]
    src = reuse.copy('design' if multi else 'singleblock')
    extra = [g, code, roof] if multi else []
    src = at(src, h, big, up, pre, n, Q, L, J, V, h, big, cap, up, pre, m, *extra)
    hs, out = guards_of(src)
    pq = hyp(LT(W.O, q))
    pn = hyp(LT(W.Z, n))
    pm = hyp(LT(W.Z, m))
    nt = hyp(LE(n, q))
    mt = hyp(LE(m, q))
    width = hyp(LE(J, h))
    checker = bounds(q, p, pq)

    @cache
    def enlarge(term):
        if term == n:
            return nt
        if term == m:
            return mt
        if term in (q, W.O):
            return pa(15, term)
        op, x, y = W.expr[term]
        assert op in ('+', '*')
        return (prod_bound if op == '*' else plus_bounds)(enlarge(x), enlarge(y))

    def compare(term, top):
        a = enlarge(term)
        return le_le(a, checker(D.data(a)[0], top))

    def small(term):
        return le_lt(compare(term, size), at(D.gt, size))
    pL = span.pos2(span.pos2(at(D.zgt, p)))
    ph = hyp(req[4])
    for _ in range(17):
        ph = span.pos2(ph)
    fit = le_le(D.factor(ph, V), weak_lt(split(frame[3], 3)[2]))
    basic = [*local0, pL, small(L), fit, le_le(weak_lt(small(mul(n, Q))), fit), width, *frame, small(W.O)]
    for pos in range(14, 22):
        f = hs[pos]
        x, y = W.expr[abs(f)][1:]
        basic.append(compare(y, x) if f < 0 else small(x))
    basic.extend([pn, pm, pa(15, Q)])
    if not multi:
        two = span.up(q, 1)
        big1 = lt_le(pq, D.factor(at(D.zgt, p), q))
        larger = lt_le(D.L(pa(10, two), D.mul_l(span.pos2(at(D.zgt, p)), big1)), pa(15, L))
        basic.extend([pa(15, J), le_lt(compare(twice(n), two), larger)])
    for idx, pr in enumerate(basic):
        assert hs[idx] == pr.f, (idx, show(hs[idx]), show(pr.f))
        out = cut(pr, out)
    pars = [h, b, u, r, n, J, p] + ([m, *extra] if multi else [])
    checks = req + [pq.f, pn.f, nt.f, pm.f, mt.f, width.f]
    return gens(pars, intros([*checks, *hs[len(basic):]], out))


if __name__ == '__main__':
    span.start(sys.argv[1])
    W.finish(build(True))
