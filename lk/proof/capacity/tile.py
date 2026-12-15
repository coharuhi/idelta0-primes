"""Turn a doubling instance into a three-to-two instance at any larger scale."""
from common import *


def init(path):
    global Z, O, b, n, x, z, y, p, u, v, d, t, m
    setup(path)
    Z, O = W.Z, W.O
    b, n, x, z, y = V(141), V(145), V(142), V(143), V(144)
    p, u, v = V(146), V(147), V(148)
    d, t = twice(b), twice(n)
    m = add(t, n)


def tile(i, j):
    return Bex(p, suc(i), Bex(u, d, Bex(v, b, conj(EQ(i, add(mul(d, p), u)),
        EQ(j, add(mul(b, p), v)), R(u, v)))))


def total(F, N, B):
    return Ball(x, N, Bex(y, B, F(x, y)))


def hit(F, N, B):
    return Bex(x, N, Bex(z, N, Bex(y, B, conj(F(x, y), F(z, y), -EQ(x, z)))))


def starting():
    return [LT(Z, b), LE(d, n)]


def source():
    return total(R, d, b), hit(R, d, b)


def lifted():
    return total(tile, m, t), hit(tile, m, t)


def total_lift(pos, wide, original):
    p, u, v = V(157), V(158), V(159)
    xi = hyp(LT(x, m))

    def quotient(lp, qr):
        def remainder(lu, ex):
            def output(lv, f):
                label = add(mul(b, p), v)
                # 2 label < (2b)p + 2b <= x + 2b < 3n + n = 2(2n)
                e = trans(four(mul(b, p), v, mul(b, p), v),
                        lift(flip(distribute_right(b, b, p)), lambda r: add(r, twice(v))))
                step1 = L(flip(e), D.add_l(mul(d, p), twice_lt(lv)))
                floor = right(flip(ex), D.in_sum(mul(d, p), u))
                step2 = D.add_r(floor, d)
                step3 = lt_le(add_lt(xi, d), D.plus_l(m, wide))
                top = H(pa(2, t, n, n), lt_trans(lt_le(step1, step2), step3))

                def large(le):
                    bad = le_lt(le_le(D.add_r(le, t), D.plus_l(label, le)), top)
                    return reject(bad, LT(label, t))
                fits = tri(label, t, lambda h: h, lambda eq: large(left(eq, pa(15, label))),
                         lambda lt: large(weak_lt(lt)))
                wit = intro_exists(tile(x, label), [(p, lp), (u, lu), (v, lv)], pack(ex, refl(label), f))
                return give(Bex(y, t, tile(x, y)), label, fits, wit)
            return get(inst(original, u, lu), v, output)
        return get(qr, u, remainder)
    return gen(x, intro(xi.f, get(at(use(at(D.div, d), twice_pos(pos)), x), p, quotient)))


def collision_back(pos, lifted_hit):
    a, c, e, k, l, r = [V(i) for i in range(150, 156)]

    def triple(lx, lz, ly, f):
        fx, fz, ne = split(f, 3)

        def i1(la, lc, le1, f1):
            ex, ey, query = split(f1, 3)

            def i2(lk, ll, lr, f2):
                ez, ey2, query2 = split(f2, 3)
                quot = D.compare(pos, a, k, *D.under(b, y, pos, a, e, le1, ey),
                                    *D.under(b, y, pos, k, r, lr, ey2))
                e2 = rw(flip(quot), lambda s: EQ(y, add(mul(b, s), r)), ey2)
                equal = cancel_left(trans(flip(ey), e2), e, r)
                same_y = rw(flip(equal), lambda s: R(l, s), query2)
                same = hyp(EQ(c, l))
                left1 = rw(quot, lambda s: EQ(x, add(mul(d, s), c)), ex)
                left2 = rw(same, lambda s: EQ(x, add(mul(d, k), s)), left1)
                diff = prove_by_contra(same.f, trans(left2, flip(ez)), ne)
                return intro_exists(hit(R, d, b), [(c, lc), (l, ll), (e, le1)], pack(query, same_y, diff))
            return wrap_ex(fz, [k, l, r], i2)
        return wrap_ex(fx, [a, c, e], i1)
    return wrap_ex(lifted_hit, [x, z, y], triple)


def first_copy(i, j, li, lj, r):
    def eqn(a, k):
        return flip(combine(lift(pa(9, a), lambda f: add(f, k)), pa(3, Z, k), pa(1, k)))
    bounds = [(Z, at(D.zgt, i)), (i, li), (j, lj)]
    return intro_exists(tile(i, j), bounds, pack(eqn(d, i), eqn(b, j), r))


def lifts(pos, wide, original_hit):
    pn = lt_le(twice_pos(pos), wide)
    dn = le_lt(wide, lt_trans(add_pos_left(n, pn), add_pos_left(t, pn)))
    bn = lt_le(add_pos_left(b, pos), wide)
    bt = lt_trans(bn, add_pos_left(n, pn))

    def triple(lx, lz, ly, f):
        a, c, ne = split(f, 3)
        return intro_exists(hit(tile, m, t), [(x, lt_trans(lx, dn)), (z, lt_trans(lz, dn)), (y, lt_trans(ly, bt))],
            pack(first_copy(x, y, lx, ly, a), first_copy(z, y, lz, ly, c), ne))
    return wrap_ex(original_hit, [x, z, y], triple)


def total_back(pos, wide, tot):
    pd = twice_pos(pos)
    pn = lt_le(pd, wide)
    dn = le_lt(wide, lt_trans(add_pos_left(n, pn), add_pos_left(t, pn)))
    xi = hyp(LT(x, d))

    def first(ly, f):
        def digits(lp, lu, lv, g):
            ex, _, r = split(g, 3)
            eq0 = flip(combine(lift(pa(9, d), lambda s: add(s, x)), pa(3, Z, x), pa(1, x)))
            q = D.compare(pd, p, Z, *D.under(d, x, pd, p, u, lu, ex), *D.under(d, x, pd, Z, x, xi, eq0))
            eu = rw(q, lambda s: EQ(x, add(mul(d, s), u)), ex)
            e = cancel_left(trans(flip(eq0), eu), x, u)
            return give(Bex(y, b, R(x, y)), v, lv, rw(flip(e), lambda i: R(i, v), r))
        return wrap_ex(f, [p, u, v], digits)
    return gen(x, intro(xi.f, get(inst(tot, x, lt_trans(xi, dn)), y, first)))


def equivalence():
    pos, wide = map(hyp, starting())
    A0, F = source()
    A1, G = lifted()
    pr = pack(intro(A0, total_lift(pos, wide, hyp(A0))), intro(A1, total_back(pos, wide, hyp(A1))),
            intro(F, lifts(pos, wide, hyp(F))), intro(G, collision_back(pos, hyp(G))))
    return gens([b, n], intros(starting(), pr))


if __name__ == '__main__':
    import sys
    init(sys.argv[1])
    W.finish(equivalence())
    print(W.total_lines, len(W.expr) - 1)
