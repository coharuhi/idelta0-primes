"""Supply the main aligned image trees at height zero and at every successor height."""
from root_book import *


def prove(book, roots):
    setup_arrays()
    fields, ctx, fs = base_keys()
    h, b, Q, J, r, aux = ctx
    j, p, i, X, _, a, Z = generic_vars()
    q, m0, C, s, f = coords(ctx)
    N = mul(C, X)
    hs = outer_hs(*fields)
    given = list(map(hyp, hs))
    table = split(law(book, *fields, *given), 3)[1]
    solo = split(table, 4)[2]
    extra = [LT(j, suc(J)), LT(X, suc(Q)), rank(q, m0, j, X)]
    bounds = list(map(hyp, extra))
    u, v = vv(3897, 2)
    k = V(1311)

    def test(span):
        return first_pred(ctx, j, p, i, span, k)

    def succ_eq(e):
        return cancel_left(combine(pa(3, W.O, u), e, pa(3, a, W.O)), u, a)
    ready = hyp(ready_formula(ctx))

    def slot(level, span, proof):
        key = main_key(j, p, i, level)
        F = lambda y: signal(ctx, key, y)
        G = lambda y: first_pred(ctx, j, p, i, span, y)
        src = at_main(ctx, j, p, level, i)
        dst = parent(ctx, j, p, level, i, N)
        main = by_height(ctx, j, p, i, level, k)
        _, left0, right0 = W.expr[-F(k)]
        other = W.expr[-right0][2]
        gate = decide(EQ(num(3), num(3)), main, other, refl(num(3)))
        distinguish(gate.f, iff(F(k), main))
        leaves = intro_all([(k, N)], combine_iff(gate, proof(main)))
        out = law(ready, *key, N, P.scale(C, last_le(bounds[1])))
        match = law(roots, *fs, j, p, i, X, level, *given, *bounds)
        return transfer(out, match, leaves, N, s, f, src, dst, F, G)

    def bottom(main):
        _, lo, hi = W.expr[main]

        def impossible(lu, lv, p0):
            e = proj(p0, 0)
            return absurd(e, neq(at(D.zgt, u)), test(W.O))
        first = cases(hyp(main), proj(hyp(lo), 1), wrap_ex(hyp(hi), [u, v], impossible))
        last = either(pair(refl(W.Z), hyp(test(W.O))), hi, False)
        return equiv(main, test(W.O), first, last)
    unit = slot(W.Z, W.O, bottom)
    la, lz, ra = map(hyp, [LT(a, suc(J)), LT(Z, suc(Q)), rank(q, m0, a, Z)])

    def step(main):
        _, lo, hi = W.expr[main]

        def more(lu, lv, p0):
            e, mark, hit = split(p0, 3)
            eq0 = succ_eq(flip(e))
            at_a = rw(eq0, lambda j: rank(q, m0, j, v), mark)
            equal = law(solo, a, la, v, lv, Z, lz, at_a, ra)
            return rw(equal, lambda t: test(mul(r, t)), hit)
        old = test(mul(r, Z))
        first = cases(hyp(main), absurd(proj(hyp(lo), 0), neflip(neq(at(D.zgt, a))), old), wrap_ex(hyp(hi), [u, v], more))
        witness0 = witness(hi, a, la, Z, lz, pack(refl(suc(a)), ra, hyp(old)))
        return equiv(main, old, first, intro(-lo, witness0))
    next0 = slot(suc(a), mul(r, Z), step)
    general = intro_all([(a, suc(J)), (Z, suc(Q))], intro(ra.f, next0))
    return gens([*fs, j, p, i, X], intros([*hs, ready.f, *extra], pair(unit, general)))


if __name__ == '__main__':
    certify(prove)
