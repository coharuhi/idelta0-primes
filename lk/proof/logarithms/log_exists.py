"""Find a chart and a short-sum frame for every positive X."""
from binary_log import *
from domains import rank


def frame_for(X, h, m):
    B = rep(radix(h), 20)
    U = rep(limit(suc(X)), 20)
    i = V(282)
    return [LT(h, m), EQ(B, suc(m)), dy(B), Bex(i, suc(U), rank(B, m, h, i)),
            LT(W.O, B), LT(W.Z, h), LT(mul(rep(h, 17), W.O), B)]


def data(X, h, m, k):
    return conj(log_graph(X, k), *frame_for(X, h, m), LE(rep(k, 13), rep(h, 17)))


def statement0(X):
    h, m, k = vv(1290, 3)
    return nested([(h, suc(limit(suc(X)))), (m, rep(radix(h), 20)), (k, X)], data(X, h, m, k))


def restrict(X, N, A, loc, book, bound):
    """Shrink the validity interval, leaving the arithmetic formula unchanged."""
    first, total, solo, advance = split(book, 4)
    d, k, j = vv(2142, 3)
    x = hyp(LT(d, suc(X)))
    dt = lt_le(x, D.add_r(bound, W.O))
    new = inst(total, d, dt)
    same = inst(solo, d, dt)
    up = inst(advance, d, lt_le(hyp(LT(d, X)), bound))
    out = [first, intro_all([(d, suc(X))], new), intro_all([(d, suc(X))], same), intro_all([(d, X)], up)]
    assert [a.f for a in out] == numbering(X, A, loc)
    return out


def prove(params, tables, arith):
    X, m, J, Q, d, k = vv(1295, 6)
    px = hyp(LT(W.Z, X))
    Z, O = W.Z, W.O
    size = suc(X)
    chart = Chart(X, 1301)
    h, n, u, g = chart.vars
    q, K, D0, A, N, T = dimensions(h, size, Q)
    B, U = rep(radix(h), 20), rep(limit(size), 20)
    objective = statement0(X)
    ceiling, solo = split(arith)
    origin = law(params, size, L(Y.zero_l(O), add_lt(px, O)))
    eq0, adjust, derive = setup_normal([q])

    def ready(lh, lm, raw):
        old, missing, *tail = split(raw, 15)
        fields, levels = tail[:-1], tail[-1]
        big = proj(old, 0)
        dq = fields[7]
        pq = proj(dq, 0)
        # q^8 <= h^16 and hence (q^8)^8192 <= h^131072.
        qsmall = setup_normal()[2](q, mul(h, h), P.scale(h, big), P.scale(num(10), big), pa(5, num(132)))
        bound = growth_le(qsmall, 3)
        pA = lt_le(pq, grow_le(pq, 3))
        v = V(282)
        ranked = get(fields[3], v, lambda lv, r: give(frame_for(X, h, m)[3], v, lv, r))
        high = rep(h, 17)
        cap = inst(fields[11], O, under(le_le(use(pa(7, q), pq), grow_le(pq, 18))))
        q10 = proj(power_dy(dq, 10, Y.products()), 0)
        one = le_le(use(pa(7, power(q, 10)), q10), same_le(flip(pa(10, power(q, 10)))))
        ample = le_lt(P.scale(high, one), cap)
        frame = [*fields[:3], ranked, *fields[4:6], ample]
        assert [p.f for p in frame] == frame_for(X, h, m)

        def level(lj, lq, record):
            low, hi, tag, _ = split(record, 4)
            qq = last_le(lq)
            book = law(tables, h, size, m, J, Q, old, missing, *fields, qq, tag)
            dQ = get(tag, V(2530), lambda _, p: proj(split(p, 4)[-1], 0))
            pQ = proj(dQ, 0)
            C = floor_size(q)
            # X < 2qQ <= q^14 Q <= N.
            two = derive(twice(O), q, fields[6], pa(5, num(10)))
            prod = Y.products()
            q12 = power(q, 12)
            pq12 = proj(power_dy(dq, 12, prod), 0)
            twoq = le_le(left(Y.prod2(q), D.times_r(two, pq)), right(pa(12, q12, mul(q, q)), D.factor(pq12, mul(q, q))))
            cQ = right(pa(12, Q, C), P.scale(Q, twoq))
            enough = le_le(cQ, right(pa(12, rep(Q, 16), mul(C, Q)), D.factor(lt_le(pQ, grow_le(pQ, 16)), mul(C, Q))))
            width = le_le(weak_lt(at(D.gt, X)), le_le(weak_lt(hi), enough))

            def install(ln, lu, lg, all0):
                facts = restrict(X, N, A, chart.index, all0, width)
                good = pack(pA, *facts)
                assert good.f == chart.good

                def top(ld, p):
                    dd, tall = split(p)

                    def index(lk, marked):
                        code = witness(Chart(X, 1261).says(k, d), h, lh, n, ln, u, lu, g, lg, pack(good, lk, marked))
                        logged = give(log_graph(X, k), d, ld, pack(dd, tall, code))
                        cost = growth_le(le_le(weak_lt(lk), bound), 13)
                        short = proj(law(solo, X, k, k, logged, logged), 1)
                        return witness(objective, h, lh, m, lm, k, short, pack(logged, *frame, cost))
                    return get(law(facts[1], d, ld, dd), k, index)
                return get(law(ceiling, X, px), d, top)
            return wrap_ex(book, [n, u, g], install)
        return wrap_ex(levels, [J, Q], level)
    result = wrap_ex(origin, [h, m], ready)
    return gen(X, intro(px.f, result))


if __name__ == '__main__':
    certify(prove)
