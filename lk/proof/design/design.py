"""Combine the constructive interval bounds with the integer collision test."""
from multipliers import *
import allocated as G, reuse, smooth


def build(multiple):
    G.setup_specs()
    smooth.Z, smooth.O = W.Z, W.O
    Q, g, prices, roof, t, x, y, k, j, d, u = vv(2150, 11)
    n, F, K, J, L, cap = G.n, G.F, G.K, G.J, G.L, G.cap
    B = mul(n, Q)
    m = G.params[-1]
    params = [Q if v == G.B else v for v in G.frame]
    data = [B if v == G.B else v for v in G.frame]
    hs, out = guards_of(at(reuse.copy('multipliers'), *data))
    assert len(hs) == 26
    first, block = split(out)
    pn, pm = hyp(hs[22]), hyp(hs[24])
    Z, O = W.Z, W.O
    q0 = add(twice(m), twice(twice(m)))
    size = hyp(LE(q0, Q))
    cost = add(twice(n), n)
    large = right(pa(12, Q, n), D.factor(lt_le(lt_trans(twice_pos(pm),
                         add_pos_left(twice(m), twice_pos(twice_pos(pm)))), size), n))
    wide = P.adjust(D.times_l(pn, size), mul(cost, twice(m)), B)
    pq = lt_le(lt_le(twice_pos(pm), D.in_sum(twice(m), twice(twice(m)))), size)
    col = apply(at(reuse.copy('column'), n, Q), pn, pq)
    two = le_le(D.in_sum(twice(n), n), D.factor(twice_pos(pm), cost))
    enough = le_le(right(pa(12, twice(m), cost), two), wide)
    assert enough.f == hs[23] and wide.f == hs[25]
    block = cut(enough, cut(wide, block))
    first = cut(enough, cut(wide, first))
    checks, allocated = guards_of(at(reuse.copy('allocated'), *data[:-1]))
    assert checks == hs[:16]
    src = at(block, t, x, j)
    p0, p1, growth = -W.expr[src.f][1], W.expr[src.f][2], None
    current = -W.expr[W.expr[p1][2]][1]

    def valid(time, limit):
        return W.sub(W.sub(current, t, time), x, limit)

    def monotone(time, limit, pr):
        def apply0(lz, lv, p):
            read, small = split(p)
            top = D.data(limit)[0]
            return intro_exists(valid(time, top), [(V(2180), lz), (V(2181), lv)], pair(read, le_le(small, limit)))
        return wrap_ex(pr, vv(2180, 2), apply0)

    def result(top, strict, proof):
        z, v = vv(2182, 2)
        assert proof.f == valid(J, top)

        def take(lz, lv, p):
            fact0, small = split(p)
            layout = apply(many(allocated, (z, lz), (v, lv)), fact0, le_lt(small, strict))
            return pair(p, layout)
        body = valid(J, top)

        def pack_it(lz, lv, p):
            facts = take(lz, lv, p)
            target = Bex(z, K, Bex(v, cap, facts.f))
            return intro_exists(target, [(z, lz), (v, lv)], facts)
        return wrap_ex(proof, [z, v], pack_it)
    guards = hs[:23] + [hs[24], size.f]
    if not multiple:
        width = hyp(LE(J, m))
        strict = hyp(LT(twice(n), L))
        eq = P.identity_eq(add(Z, J), J)
        one = apply(at(block, Z, n, J), width, left(flip(eq), pa(15, J)), first)
        full = rw(eq, lambda a: valid(a, twice(n)), one)
        final = result(twice(n), strict, full)
        return gens(params, intros(guards + [width.f, strict.f], pair(col, final)))
    # An explicit tape records n,2n,4n,...,roof, at g+1 positions.
    lg = hyp(LE(g, A.H0))
    fit = hyp(LE(J, mul(m, g)))
    lp = hyp(LT(prices, K))
    last = hyp(A.read(prices, g, roof))
    bound = hyp(LT(roof, L))
    start = hyp(A.read(prices, Z, n))
    steps = hyp(Ball(k, g, Bex(x, F, Bex(y, F, conj(A.read(prices, k, x),
                                      A.read(prices, suc(k), y), EQ(y, twice(x)))))))

    def claim(k):
        return IF(LT(k, suc(g)), Ball(u, F, IF(A.read(prices, k, u),
                Ball(j, suc(J), IF(LE(j, mul(m, k)), valid(j, u))))))
    lu = hyp(LT(u, F))
    zero = hyp(A.read(prices, Z, u))
    # The first digit fits because B is a positive multiple of n, with Q >= 2.
    big = lt_le(add_pos_left(n, pn), le_le(enough, hyp(hs[7])))
    eu = A.same(prices, lp, Z, at(D.zgt, A.H0), u, lu, n, big, zero, start)
    zero_len = hyp(LE(j, mul(m, Z)))
    ej = D.anti(right(pa(9, m), zero_len), pa(5, j))
    start0 = rw(flip(ej), lambda a: valid(a, n), first)
    start0 = rw(flip(eu), lambda a: valid(j, a), start0)
    origin = intro(LT(Z, suc(g)), intro_all([(u, F)], intro(zero.f,
               intro_all([(j, suc(J))], intro(zero_len.f, start0)))))
    lk = hyp(LT(suc(k), suc(g)))
    prev = use(at(D.pred, k, g), lk)
    earlier = use(hyp(claim(k)), lt_trans(prev, at(D.gt, g)))
    lj = hyp(LT(j, suc(J)))
    small = hyp(LE(j, mul(m, suc(k))))
    rd = hyp(A.read(prices, suc(k), u))

    def advance(lx, ly, details):
        a, b, c = split(details, 3)
        eq = trans(A.same(prices, lp, suc(k), add_lt(lt_le(prev, lg), O), u, lu, y, ly, rd, b), c)
        before = use(inst(earlier, x, lx), a)
        target = mul(m, k)

        def short(p):
            valid0 = use(inst(before, j, lj), p)
            return monotone(j, D.in_sum(x, x), valid0)

        def extra(p):
            def plus(t0, e):
                limit = left(flip(e), right(D.succmul(m, k), small))
                diff = P.cancel(limit, t0, m, target)
                prior = use(inst(before, target, lt_trans(p, lj)), pa(15, target))
                inrange = left(flip(e), D.from_succ(j, J, lj))
                res = apply(at(block, target, x, t0), diff, inrange, prior)
                return rw(e, lambda l: valid(l, twice(x)), res)
            return smooth.gap_le(target, j, d, weak_lt(p), plus)
        choice = by_cases(LE(j, target), short, extra)
        return rw(flip(eq), lambda l: valid(j, l), choice)
    next_ = wrap_ex(inst(steps, k, prev), [x, y], advance)
    step = intro(lk.f, intro_all([(u, F)], intro(rd.f, intro_all([(j, suc(J))], intro(small.f, next_)))))
    final = use(at(induction(k, claim(k), origin, step), g), at(D.gt, g))
    lr = lt_le(lt_trans(bound, hyp(hs[5])), hyp(hs[6]))
    at_end = use(inst(final, roof, lr), last)
    proof = use(inst(at_end, J, at(D.gt, J)), fit)
    layout = result(roof, bound, proof)
    return gens([*params, g, prices, roof], intros(guards + [
        lg.f, fit.f, lp.f, start.f, steps.f, last.f, bound.f], pair(col, layout)))


if __name__ == '__main__':
    A.setup0(sys.argv[1])
    W.finish(build(True))
