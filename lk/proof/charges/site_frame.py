"""The S383 rank frame has space for all component sums and all diagonal sums."""
from word_data import *
from sized_layout import actual_hs, radix, up, scale, limit, grow_le, power


def prove():
    h, b, m, J, Q, Y, j = fields = vv(2217, 7)
    x, s = vv(2564, 2)
    q = radix(up(h))
    n = row(x)
    w, K, ceiling = rep(q, 15), rep(q, 16), rep(q, 18)
    B, U = scale(h, b, m)[1:3]
    high = rep(h, 17)
    hs = [*actual_hs(*fields), LT(n, rep(q, 3)), LE(s, K)]
    _, _, *given, depth, small = map(hyp, hs)
    O = W.O
    v = V(282)
    rank0 = Bex(v, suc(U), frame_rank(B, m, h, v))
    fixed = get(given[3], v, lambda lv, p: give(rank0, v, lv, p))
    frame0 = [*given[:3], fixed, *given[4:6]]
    pq = proj(given[7], 0)
    # w <= K, n < q^8 <= K, w*s <= K^2
    upto = lambda i: grow_le(lt_le(pq, grow_le(pq, i)), 16 - i)
    short = le_le(upto(15), given[10])
    length = le_le(weak_lt(depth), le_le(upto(3), given[10]))
    square0 = prod_bound(upto(15), small)
    top = lt_le(pq, grow_le(pq, 17))
    sqle = D.factor(top, rep(q, 17))
    Cle = le_le(square0, sqle)
    upper = le_le(grow_le(lt_le(pq, grow_le(pq, 16)), 2), pa(15, ceiling))
    unit = le_le(use(pa(7, q), pq), grow_le(pq, 18))
    small0 = le_le(small, upper)
    big = inst(given[11], ceiling, at(D.gt, ceiling))
    norm, adj, derive = setup_normal([q])
    two = le_le(derive(twice(O), q, given[6], pa(5, num(10))), adj(D.factor(lt_le(pq, grow_le(pq, 3)), q), q, power(q, 9)))
    p9 = lt_le(twice_pos(pa(6)), two)
    twice_fits = le_le(two, adj(D.factor(pq, power(q, 9)), power(q, 9), power(q, 10)))
    one_fits = le_le(D.in_sum(O, O), twice_fits)

    def room(p):
        return le_lt(P.scale(high, prod_bound(one_fits, p)), big)

    def single(p):
        return L(lift(Y_one(D.data(p)[1]), lambda v: mul(high, v)), room(p))

    def Y_one(t):
        return trans(pa(12, O, t), pa(10, t))
    c = mul(w, s)
    squares = prod_bound(square0, square0)
    le = prod_bound(twice_fits, squares)
    exactly = combine(distribute_right(O, O, mul(c, c)), P.both(Y_one(mul(c, c)), Y_one(mul(c, c)), add))
    last = le_lt(P.scale(high, left(exactly, le)), big)
    out = pack(*frame0, single(small0), short, single(unit), single(Cle), length, last)
    return gens([*fields, x, s], intros(hs, out))


if __name__ == '__main__':
    run(prove)
