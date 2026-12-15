"""One common outer bound pays for every row in the shifted, lane and full product matrices."""
from threshold_height import *
from site_frame import actual_hs, scale


def prove():
    h, b, m, J, Q, Y, j = fields = vv(2217, 7)
    x, s, D0 = vv(2572, 3)
    q = radix(up(h))
    n = row(x)
    w, K, limit = rep(q, 15), rep(q, 16), rep(q, 18)
    A = rep(q, 3)
    c = mul(w, s)
    test = cell(c)
    coeff = power(q, 10)
    outer = mul(coeff, limit)
    hs = [*actual_hs(*fields), LT(n, A), LE(s, rep(q, 12)), LE(D0, K)]
    *src, depth, small, den = map(hyp, hs)
    data = src[2:]
    low = split(src[0], 4)[0]
    high = rep(h, 17)
    pq = proj(data[7], 0)

    def grow(i, j):
        return grow_le(lt_le(pq, grow_le(pq, i)), j - i)
    fit = le_le(small, grow(12, 16))
    first = split(law(previous('site_frame'), *fields, x, s, *src, depth, fit), 12)[:6]
    length = law(previous('threshold_height'), h, s, low, small)
    roomy = inst(data[11], limit, at(D.gt, limit))
    _, adj, derive = setup_normal([q])
    two = twice(W.O)
    L = le_le(derive(two, q, data[6], pa(5, num(10))), grow_le(pq, 16))
    a10 = adj(D.factor(lt_le(pq, grow_le(pq, 3)), q), q, power(q, 9))
    q10 = le_le(a10, adj(D.factor(pq, power(q, 9)), power(q, 9), coeff))
    one = le_le(use(pa(7, q), pq), q10)
    lt0 = lt_le(pa(6), one)
    cap = D.factor(lt0, limit)
    den_bound = le_le(le_le(den, grow(16, 18)), cap)
    # W*s <= W^2=K. Hence 2(Ws)^2 D <= K^4.
    c_le = prod_bound(pa(15, w), le_le(small, grow(12, 15)))
    cell_le = prod_bound(prod_bound(L, growth_le(c_le, 1)), den)
    value = mul(test, D0)
    t = mul(c, c)
    reduce = combine(distribute_right(W.O, W.O, t), P.both(trans(pa(12, W.O, t), pa(10, t)), trans(pa(12, W.O, t), pa(10, t)), add))
    cell_le = left(lift(reduce, lambda z: mul(z, D0)), cell_le)
    cell_le = right(combine(lift(pa(12, K, mul(K, K)), lambda v: mul(v, K)), pa(11, mul(K, K), K, K)), cell_le)
    comp = le_le(le_le(c_le, grow(16, 18)), cap)
    covered = le_le(cell_le, cap)
    # Bound 4x, x and the whole length by q^10.
    base = weak_lt(depth)
    smallx = le_le(short_rows(x), base)
    four = derive(num(4), q, data[6], pa(5, num(8)))
    two_more = adj(D.factor(pq, q), q, mul(q, q))
    wide = adj(prod_bound(le_le(four, two_more), smallx), twice(twice(x)), coeff)
    one_step = adj(D.factor(pq, A), A, power(q, 9))
    up2 = le_le(one_step, adj(D.factor(pq, power(q, 9)), power(q, 9), coeff))

    def frame0(k, upper):
        length0 = le_le(upper, le_le(adj(D.factor(lt_le(pq, grow_le(pq, 1)), coeff), coeff, power(q, 12)),
                               le_le(adj(D.factor(lt_le(pq, grow_le(pq, 2)), power(q, 12)), power(q, 12), rep(q, 4)), le_le(grow(4, 16), data[10]))))
        return pack(*first, roomy, length0, comp, covered, prod_bound(upper, cell_le),
                    le_lt(P.scale(high, den_bound), roomy), length)
    lane0 = frame0(x, le_le(smallx, up2))
    controls = pack(frame0(twice(twice(x)), wide), lane0, lane0, frame0(n, le_le(base, up2)))
    return gens([*fields, x, s, D0], intros(hs, pair(fit, controls)))


if __name__ == '__main__':
    run(prove)
