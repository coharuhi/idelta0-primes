"""Dyadic induction on the whole lifted integer range with fewer than q^8 doubling steps."""
from walk_at_rank import *
from height import property0, depth
from precision import power


def prove():
    q, m, J, Q, X, c = vv(2690, 6)
    t, r = vv(1146, 2)
    a, k, s, u = vv(2696, 4)
    Z, O = W.Z, W.O
    hs = [*base_laws(q, m, J, Q), LE(num(16), q)]
    *ground, wide = map(hyp, hs)
    pq = proj(ground[2], 0)
    T = mul(floor_size(q), Q)
    F = depth(q, J)
    N = lift_size(Q, floor_size(q))
    eq, adj, derive = setup_normal()

    def seen(x, h):
        return Bex(V(2599), suc(h), property0(x, V(2599)))

    def good(x, h):
        return every([(a, suc(x))], [smooth.dy(a)], seen(a, h))

    def wrap(x, proof):
        return intro_all([(a, suc(x))], intro(smooth.dy(a), proof))

    def change(y, v):
        tag, args = PN.locate(y)
        if tag == 178 and len(args) == 1:
            return good(mul(X, args[0]), add(c, v))
        return R(y, v)
    lower = apply(at(expand.copy('height', change), q, m, J, Q), *ground)
    init = hyp(property0(O, Z))
    step = hyp(W.All([t, r], chain(smooth.dy(t), property0(t, r), property0(twice(t), suc(r)))))
    da = hyp(smooth.dy(a))

    def one():
        small = D.from_succ(a, O, hyp(LT(a, suc(O))))
        v = D.anti(small, use(pa(7, a), proj(da, 0)))
        val = rw(flip(v), lambda x: property0(x, Z), init)
        return wrap(O, give(seen(a, Z), Z, at(D.gt, Z), val))

    def double(x, h):
        old = hyp(good(x, h))
        px = hyp(LT(Z, x))
        lt = D.from_succ(a, twice(x), hyp(LT(a, suc(twice(x)))))

        def keep(le):
            return get(use(inst(old, a, D.bounded_succ(le)), da), k,
                 lambda lk, p: give(seen(a, suc(h)), k, lt_trans(lk, at(D.gt, suc(h))), p))

        def split0(gt):
            def half(lu, hit):
                du = use(at(smooth.dy_half(), u), rw(flip(hit), smooth.dy, da))
                fit = smooth.halve_le(left(flip(hit), lt))

                def advance(lk, p):
                    next0 = apply(at(step, u, k), du, p)
                    return give(seen(a, suc(h)), suc(k), add_lt(lk, O), rw(hit, lambda y: property0(y, suc(k)), next0))
                return get(use(inst(old, u, D.bounded_succ(fit)), du), k, advance)
            return get(smooth.is_even(da, le_lt(use(pa(7, x), px), gt)), u, half)
        return wrap(twice(x), by_cases(LT(x, a), split0, keep))

    def pos(p, q):
        return D.L(pa(9, D.data(p)[1]), D.mul_l(p, q))

    def powerpos(k):
        if k == 1:
            return pq
        d = powerpos(k // 2)
        return pos(d, d) if k % 2 == 0 else pos(pq, pos(d, d))
    pc = pos(powerpos(2), powerpos(12))
    pt = pos(pc, proj(proj(ground[3], 0), 0))
    positive = hyp(LT(Z, X))
    start = rw(flip(pa(10, X)), lambda x: good(x, c), hyp(good(X, c)))
    start = rw(flip(pa(1, c)), lambda a: good(mul(X, O), a), start)
    dt = hyp(smooth.dy(t))
    grow = double(mul(X, t), add(c, r))
    grow = cut(pos(positive, proj(dt, 0)), grow)
    grow = rw(flip(pa(14, X, t, t)), lambda y: good(y, suc(add(c, r))), grow)
    grow = rw(pa(2, c, r, O), lambda y: good(mul(X, twice(t)), y), grow)
    rule = gens([t, r], intros([dt.f, good(mul(X, t), add(c, r))], grow))
    result = apply(lower, start, rule)

    def final(lk, g):
        value = use(inst(g, a, hyp(LT(a, suc(mul(X, T))))), da)

        def raise0(ls, p):
            up = D.add_r(D.plus_l(c, D.from_succ(k, F, lk)), O)
            return give(seen(a, add(c, F)), s, lt_le(ls, up), p)
        return wrap(mul(X, T), get(value, s, raise0))
    enlarged = get(use(inst(result, T, at(D.gt, T)), smooth_top(q, Q, ground)), k, final)

    def export(proof):
        return gens([X, c], intros([positive.f, good(X, c)], proof))
    grow0 = export(enlarged)
    first = apply(at(grow0, O, Z), pa(6), one())
    first = rw(smooth.one_l(T), lambda x: good(x, add(Z, F)), first)
    first = rw(smooth.zero_l(F), lambda h: good(T, h), first)
    price, powerT, pp = F, T, pt
    # Squaring the multiplier uses the same universal step twice.
    for _ in range(16):
        now = apply(at(grow0, X, c), positive, hyp(good(X, c)))
        nxt = apply(at(grow0, mul(X, powerT), add(c, price)), pos(positive, pp), now)
        val = rw(pa(11, X, powerT, powerT), lambda x: good(x, add(add(c, price), price)), nxt)
        val = rw(pa(2, c, price, price), lambda h: good(mul(X, square(powerT)), h), val)
        grow0 = export(val)
        pp = pos(pp, pp)
        price, powerT = twice(price), square(powerT)
    full = apply(at(grow0, T, F), pt, first)
    fits = P.scale(T, growth_le(D.factor(pc, Q), 16))
    value = use(inst(full, a, lt_le(hyp(LT(a, suc(N))), D.add_r(fits, O))), da)
    limit = power(q, 8)
    leJ = le_le(weak_lt(ground[0]), right(flip(ground[1]), weak_lt(at(D.gt, m))))
    le14 = derive(num(14), q, wide, pa(5, num(2)))
    le2 = derive(twice(O), q, wide, pa(5, num(14)))
    first0 = derive(add(num(14), J), square(q), leJ, le14, P.scale(q, le2))
    short = adj(D.times_r(first0, pq), F, power(q, 3))
    total = short
    for i in range(3, 7):
        total = le_le(total, adj(D.factor(pq, power(q, i)), power(q, i), power(q, i + 1)))
        for _ in range(4):
            short = plus_bounds(short, short)
        short = le_le(short, adj(D.times_r(wide, powerpos(i)), D.data(short)[0], power(q, i + 1)))
    tight = derive(num(3), q, wide, pa(5, num(13)))
    _, _, derive = setup_normal([F, price])
    cap = derive(suc(add(F, price)), limit, total, short, use(pa(7, power(q, 7)), powerpos(7)), P.scale(power(q, 7), tight))
    out = get(value, s, lambda ls, p: give(Bex(s, limit, property0(a, s)), s, lt_le(ls, cap), p))
    return gens([q, m, J, Q], intros([*hs, init.f, step.f], wrap(N, out)))


def smooth_top(q, Q, ground):
    product = smooth.products()
    from advance_rank import mult
    from raised import grow_dy
    dy = ground[2]
    two = grow_dy(product, dy, 1)
    three = mult(product, dy, two)
    twelve = grow_dy(product, three, 2)
    return mult(product, mult(product, two, twelve), proj(ground[3], 0))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
