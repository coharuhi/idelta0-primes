"""At a genuine rank the selected cube is a square with at least two rows."""
from actual_indices import *
from clockmarks import mark
from precision import power


def is_square(d):
    u = V(2210)
    return Bex(u, suc(d), AND(dy(u), EQ(mul(u, u), d)))


def put(d, u, du, e):
    return give(is_square(d), u, under(right(e, D.factor(proj(du, 0), u))), pair(du, e))


def square_powers():
    q, s, d, x, u, i = vv(2211, 6)
    large, dq, ds, sq = map(hyp, [LT(W.O, q), dy(q), dy(s), EQ(mul(s, s), q)])
    prev = E0.theorem()
    prod = Y.products()

    def f(d):
        return IF(mark(q, d), is_square(d))

    def prove0(ih):
        h = hyp(mark(q, d))

        def one(e):
            return put(d, W.O, Y.dy_one(), trans(pa(10, W.O), e))

        def more(gt):
            def earlier(lx, body):
                qx, mx = split(body)

                def choose(lu, info):
                    du, ex = split(info)
                    root = mul(s, u)
                    new = combine(eq(mul(root, root), mul(mul(s, s), mul(u, u))),
                        lift(sq, lambda v: mul(v, mul(u, u))), lift(ex, lambda v: mul(q, v)), qx)
                    return put(d, root, mult(prod, ds, du), new)
                return get(use(ih(x, lx), mx), u, choose)
            return get(law(prev, q, d, large, dq, h, gt), x, earlier)
        return intro(h.f, with_le(use(pa(7, d), proj(proj(h, 0), 0)), more, one))
    return gens([q, s], intros([large.f, dq.f, ds.f, sq.f], strong(d, f, prove0, i)))


def actual_hs(h, b, m, J, Q, y, j):
    q = radix(up(h))
    return [*rank_hyp(h, b, m, J, Q, y), rank(q, suc(up(h)), j, y)]


def prove():
    h, b, m, J, Q, y, j = fields = vv(2217, 7)
    s, l, u, a, v = vv(2224, 5)
    hs = actual_hs(*fields)
    old, miss, *data = map(hyp, hs)
    q, K, D0, A0, N, T = dimensions(h, b, Q)
    C = floor_size(q)
    M = mul(C, y)
    dq = data[7]
    dy0 = proj(data[-1], 0)
    pq = proj(dq, 0)
    norm, adj, derive = setup_normal([q])
    four = setup_normal()[2](num(4), q, pa(5, mul(num(4), h)), pa(5, num(4)))
    big = lt_le(at(D.gt, W.O), derive(twice(W.O), q, four, pa(5, num(2))))
    tag = pair(dy0, get(proj(data[-1], 1), l, lambda ll, r: give(W.sub(Y.witness(y), Y.q, q), l, ll, proj(r, 0))))

    def read(_, p):
        ds, e = split(p)
        return law(square_powers(), q, s, big, dq, ds, e, y, tag)
    sq = get(data[8], s, read)
    prod = Y.products()

    def pwr(i):
        if i == 1:
            return dq
        x = pwr(i // 2)
        r = mult(prod, x, x)
        return mult(prod, dq, r) if i % 2 else r

    def goal(v):
        return conj(dy(v), EQ(mul(v, v), M), LE(num(4), v))

    def root(_, p):
        du, e = split(p)
        code = power(q, 7)
        g = mul(code, u)
        dg = mult(prod, pwr(7), du)
        mg = combine(norm(mul(g, g), mul(C, mul(u, u))), lift(e, lambda t: mul(C, t)))
        size = right(pa(12, u, code), D.factor(proj(du, 0), code))
        high = le_le(four, le_le(right(norm(mul(power(q, 6), q), code), D.factor(proj(pwr(6), 0), q)), size))
        lg = under(right(mg, D.factor(proj(dg, 0), g)))
        return give(Bex(v, suc(M), goal(v)), g, lg, pack(dg, mg, high))

    def upper(_, p):
        rank0 = split(p, 4)[-1]
        dQ = proj(rank0, 0)
        lq = le_le(D.factor(pq, y), data[-2])
        low = P.scale(C, lq)
        pos = proj(grow_dy(prod, dQ, 16), 0)
        return le_le(low, right(pa(12, rep(Q, 16), mul(C, Q)), D.factor(pos, mul(C, Q))))
    return gens(fields, intros(hs, pair(get(data[-4], a, upper), get(sq, u, root))))


if __name__ == '__main__':
    certify(prove)
