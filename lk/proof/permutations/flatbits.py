"""Combine independently masked high and low coordinates into a masked address."""
from bitappend import *
from xormask import graph, xor
from fourguesses import truthproof
import product as PP


def combine_mask():
    Z, O = W.Z, W.O
    q, r, x, t, X, T, i = vv(2158, 7)
    a, b, u = vv(2165, 3)

    def salt(i):
        return R(i, Z)

    def high(i):
        return salt(mul(q, i))

    def point(x, t):
        return PP.write_pair(q, t, x)
    dq = hyp(Y.dy(q))
    pq = proj(dq, 0)
    lt, lT = hyp(LT(t, q)), hyp(LT(T, q))
    mx = hyp(graph(r, high, x, X))
    mt = hyp(graph(q, salt, t, T))
    dy = hyp(Y.dy(i))
    pi = proj(dy, 0)
    div = E0.divide(row.half)

    def propagate(early, late, correction):
        left, right = bit(i, point(x, t)), bit(i, point(X, T))
        a, b = [W.expr[proj(p, 0).f][2] for p in (early, late)]
        assert correction.f == iff(b, xor(a, salt(i)))
        target = iff(right, xor(left, salt(i)))

        def loop(data):
            if len(data) < 3:
                f = [left, a, salt(i)][len(data)]

                def step(p):
                    return loop([*data, p])
                return by_cases(f, step, step)
            truth = {h.f: h for h in data}
            for p in (early,):
                ok, b0 = truthproof(p.f, truth)
                if not ok:
                    return absurd(p, b0, target)
            flag = xor(a, salt(i))
            ok, pr = truthproof(flag, truth)
            if ok:
                result = use(proj(late, 1), use(proj(correction, 1), pr))
            else:
                no = prove_by_contra(b, use(proj(correction, 0), hyp(b)), pr)
                result = prove_by_contra(right, use(proj(late, 0), hyp(right)), no)
            truth[result.f] = result
            valid, pr = truthproof(target, truth)
            assert valid
            return pr
        return loop([])

    def small(li):
        limit = apply(at(A.spacing, i, q), dy, dq, li)
        divides = apply(at(div, twice(i), q), limit, use(at(A.dbl, i), dy), dq)

        def got(lu, scale):
            def low(x, t):
                def read(la, lb, e):
                    w = point(x, t)
                    eq = combine(lift(flip(scale), lambda y: add(mul(y, x), t)),
                         lift(e, lambda v: add(mul(mul(twice(i), u), x), v)),
                         P.identity_eq(add(mul(mul(twice(i), u), x), add(mul(twice(i), a), b)),
                                       add(mul(twice(i), add(mul(u, x), a)), b)))
                    return combine_iff(value(i, add(mul(u, x), a), w, eq, lb, pi), reflect(value(i, a, t, e, lb, pi)))
                return wrap_ex(at(use(at(D.div, twice(i)), twice_pos(pi)), t), [a, b], read)
            return propagate(low(x, t), low(X, T), use(inst(mt, i, li), dy))
        return get(divides, u, got)

    def large(qi):
        def got(lu, scale):
            du = apply(at(E0.divisor(), i, q, u), dy, scale)
            pu = proj(du, 0)
            qru = D.H(pa(12, r, q), hyp(LT(i, mul(r, q))))
            ur = prove_by_contra(LE(r, u), D.L(flip(scale), qru), D.times_l(pq, hyp(LE(r, u))))

            def top(x, t, lt):
                def read(la, lb, e):
                    w = point(x, t)
                    bot = point(b, t)
                    bound = D.H(lift(scale, twice), D.H(pa(14, q, u, u), PPhigh(pq, lt, lb)))
                    left = add(mul(q, add(mul(twice(u), a), b)), t)
                    eq = combine(lift(e, lambda k: point(k, t)), P.identity_eq(left, add(mul(twice(mul(q, u)), a), bot)),
                               lift(scale, lambda v: add(mul(twice(v), a), bot)))

                    def yes(bu):
                        gt = D.H(scale, PPhigh(pq, lt, bu))
                        return both_false(gt, bu)

                    def no(ub):
                        gt = right0(scale, le_le(D.times_l(pq, ub), D.in_sum(mul(q, b), t)))
                        return both_true(gt, ub)
                    compare = by_cases(LT(b, u), yes, no)
                    return combine_iff(combine_iff(value(i, a, w, eq, bound, pi), compare), reflect(value(u, a, x, e, lb, pu)))
                return wrap_ex(at(use(at(D.div, twice(u)), twice_pos(pu)), x), [a, b], read)
            event = use(inst(mx, u, ur), du)
            change = rw(scale, lambda i: iff(bit(u, X), xor(bit(u, x), salt(i))), event)
            return propagate(top(x, t, lt), top(X, T, lT), change)
        return get(apply(at(div, q, i), qi, dq, dy), u, got)

    def PPhigh(pq, t, b):
        base = D.data(pq)[1]
        a, n = D.data(b)
        return lt_le(D.H(flip(D.succmul(base, a)), D.add_l(mul(base, a), t)), D.times_l(pq, D.discard(a, n, b)))
    right0 = D.left
    result = by_cases(LT(i, q), small, large)
    statement = intro_all([(i, mul(r, q))], intro(dy.f, result))
    return gens([q, r, x, t, X, T], intros([dq.f, lt.f, lT.f, mx.f, mt.f], statement))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(combine_mask())
