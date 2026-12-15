"""Generate ordinary first-order proofs about powers with no exponent variable."""
from common import *
import tile as T


def init(path):
    global Z, O, two, a, c, k, l, z, q, f, b, n
    T.init(path)
    Z, O, b, n = T.Z, T.O, T.b, T.n
    two = twice(O)
    a, c, k, l, z, q, f = map(V, range(240, 247))


def even(x):
    return Bex(k, suc(x), EQ(twice(k), x))


def dy(x):
    return AND(LT(Z, x), Ball(a, suc(x), Ball(c, suc(x),
            chain(EQ(mul(a, c), x), LT(O, a), even(a)))))


def mark(x):
    return AND(dy(x), Bex(l, suc(x), EQ(add(x, l), add(O, mul(q, l)))))


def zero_l(x):
    return combine(pa(3, Z, x), pa(1, x))


def one_l(x):
    return combine(pa(12, O, x), pa(10, x))


def prod2(x):
    return combine(distribute_right(O, O, x), lift(one_l(x), lambda y: twice(y)))


def by2(x):
    return combine(pa(14, x, O, O), lift(pa(10, x), lambda y: twice(y)))


def eq_twice(e):
    _, u, _ = W.expr[D.data(e)[0]]
    _, v, _ = W.expr[D.data(e)[1]]

    def bad(lt, proof):
        return reject(L(proof, twice_lt(lt)), EQ(u, v))
    return tri(u, v, lambda t: bad(t, e), lambda t: t, lambda t: bad(t, flip(e)))


def halve_le(le):
    d2, x2 = D.data(le)
    d, x = W.expr[d2][1], W.expr[x2][1]
    bad = hyp(LT(d, x))
    return prove_by_contra(bad.f, twice_lt(bad), le)


def factor_bounds(pos, e):
    # Positive x=uv gives u,v <= x even if positivity of factors is not supplied.
    prod, x = D.data(e)
    _, u, v = W.expr[prod]

    def zero(eq):
        cut0 = combine(flip(e), lift(flip(eq), lambda t: mul(u, t)), pa(9, u))
        return reject(H(cut0, pos), LE(u, x))

    def positive(p):
        return right(e, right(pa(12, v, u), D.factor(p, u)))
    return caseZero(v, zero, positive), right(e, D.factor(pos_left(pos, e), v))


def pos_left(pos, e):
    prod, x = D.data(e)
    _, u, v = W.expr[prod]
    eq = hyp(EQ(Z, u))
    t = combine(flip(e), lift(flip(eq), lambda t: mul(t, v)), pa(12, Z, v), pa(9, v))
    return caseZero(u, lambda _: reject(H(t, pos), LT(Z, u)), lambda p: p)


def is_even(pw, large):
    pos, prop = split(pw)
    x = D.data(pos)[1]
    return apply(inst(inst(prop, x, at(D.gt, x)), O, lt_trans(large, at(D.gt, x))), pa(10, x), large)


def dy_one():
    bad = le_lt(D.from_succ(a, O, hyp(LT(a, suc(O)))), hyp(LT(O, a)))
    return pair(pa(6), gens_bounded(O, reject(bad, even(a))))


def gens_bounded(x, result):
    return intro_all([(a, suc(x)), (c, suc(x))], intros([EQ(mul(a, c), x), LT(O, a)], result))


def gap_le(x, y, w, bound, fn):
    # Carry the additive difference through a finite case split.
    d = IF(LT(x, y), Bex(w, suc(y), EQ(add(x, w), y)))

    def diff(h):
        return get(use(fact(d, line('pa', 4, x, y, w)), h), w, lambda _, eq: fn(w, eq))
    return with_le(bound, diff, lambda eq: fn(Z, trans(pa(1, x), eq)))


def dy_double():
    # An odd divisor a=(2t+1) of 2x gives 2(tc)+c=2x. Take s=x-tc,
    # cancel 2tc and then 2. Thus c=2s and as=x.
    x, t, r, w = map(V, range(250, 254))
    pw = hyp(dy(x))
    pos, prop = split(pw)
    e = hyp(EQ(mul(a, c), twice(x)))
    big = hyp(LT(O, a))

    def quotient(lt, lr, rem):
        main = combine(rem, lift(prod2(t), lambda i: add(i, r)))

        def if_even(eq):
            half = combine(main, lift(eq, lambda i: add(twice(t), i)), pa(1, twice(t)))
            return give(even(a), t, lt, flip(half))

        def if_odd(eq):
            val = trans(main, lift(eq, lambda i: add(twice(t), i)))
            tc = mul(t, c)
            calc = combine(lift(flip(one_l(c)), lambda i: add(twice(tc), i)),
                         lift(flip(distribute_right(t, t, c)), lambda i: add(i, mul(O, c))),
                         flip(distribute_right(twice(t), O, c)), lift(flip(val), lambda i: mul(i, c)), e)
            small = halve_le(right(calc, D.in_sum(twice(tc), c)))

            def diff(s, g):
                decomp = trans(flip(four(tc, s, tc, s)), lift(g, twice))
                half_c = cancel_left(trans(calc, flip(decomp)), c, twice(s))
                prod = combine(flip(pa(14, a, s, s)), lift(flip(half_c), lambda i: mul(a, i)), e)
                divides = eq_twice(prod)
                la, ls = factor_bounds(pos, divides)
                return apply(inst(inst(prop, a, D.bounded_succ(la)), s, D.bounded_succ(ls)), divides, big)
            return gap_le(tc, x, w, small, diff)
        # 0 <= r < 2 gives the two possible remainders.
        return cases(use(at(D.last, r, O), lr),
            if_even(D.anti(hyp_le_zero(r, hyp(LT(r, O))), pa(5, r))), if_odd(hyp(EQ(r, O))))
    out = wrap_ex(at(use(at(D.div, two), twice_pos(pa(6))), a), [t, r], quotient)
    return gen(x, intro(pw.f, pair(twice_pos(pos), gens_bounded(twice(x), out))))


def hyp_le_zero(r, lt):
    return caseZero(r, lambda eq: same_le(flip(eq)), lambda p: absurd(lt, use(pa(7, r), p), LE(r, Z)))


def dy_half():
    # A divisor of x also divides 2x.
    x = V(255)
    pw = hyp(dy(twice(x)))
    pos, prop = split(pw)
    eq = hyp(EQ(Z, x))
    val = lift(eq, twice)
    px = caseZero(x, lambda _: reject(H(combine(flip(val), pa(1, Z)), pos), LT(Z, x)), lambda p: p)
    la = lt_le(hyp(LT(a, suc(x))), D.add_r(D.in_sum(x, x), O))
    lc = D.bounded_succ(plus_bounds(*[D.from_succ(c, x, hyp(LT(c, suc(x))))] * 2))
    e = hyp(EQ(mul(a, c), x))
    lifted = trans(pa(14, a, c, c), lift(e, twice))
    result = apply(inst(inst(prop, a, la), twice(c), lc), lifted, hyp(LT(O, a)))
    return gen(x, intro(pw.f, pair(px, gens_bounded(x, result))))


def dy_product(dbl, half):
    # Strong induction via the bounded predicate forall y<i, Dy(y) -> Dy(x*y).
    x, y, i, h = map(V, range(256, 260))
    px = hyp(dy(x))

    def I(t):
        return Ball(y, t, IF(dy(y), dy(mul(x, y))))
    base = gen(y, intros([LT(y, Z), dy(y)], absurd(hyp(LT(y, Z)), pa(5, y), dy(mul(x, y)))))
    ih = hyp(I(i))
    py = hyp(dy(y))

    def at_i(e):
        def one(eq):
            f = combine(lift(eq, lambda r: mul(x, r)), pa(10, x))
            return rw(flip(f), dy, px)

        def many(p):
            def got(_, val):
                dyh = use(at(half, h), rw(flip(val), dy, py))
                less = H(val, add_pos_left(h, proj(dyh, 0)))
                sub = use(inst(ih, h, H(e, less)), dyh)
                out = use(at(dbl, mul(x, h)), sub)
                g = combine(flip(pa(14, x, h, h)), lift(val, lambda r: mul(x, r)))
                return rw(g, dy, out)
            return get(is_even(py, p), h, got)
        return with_le(use(pa(7, y), proj(py, 0)), many, lambda eq: one(flip(eq)))
    ly = hyp(LT(y, suc(i)))
    step = cases(use(at(D.last, y, i), ly), use(inst(ih, y, hyp(LT(y, i))), py), at_i(hyp(EQ(y, i))))
    all_ = induction(i, I(i), base, gen(y, intros([ly.f, py.f], step)))
    return gen(x, intro(px.f, gen(h, inst(at(all_, suc(h)), h, at(D.gt, h)))))


def mark_one():
    e = trans(pa(1, O), flip(trans(lift(pa(9, q), lambda t: add(O, t)), pa(1, O))))
    return pair(dy_one(), give(-W.expr[-mark(O)][2], Z, at(D.zgt, O), e))


def witness(x):
    return Bex(l, suc(x), EQ(add(x, l), add(O, mul(q, l))))


def advance(prod, large, pq, pz):
    # z=1+(q-1)l, z'=qz, l'=z+l. No subtraction in the proof.
    dz, tag = split(pz)
    new = use(at(use(at(prod, q), pq), z), dz)

    def got(small, eq):
        zp = proj(dz, 0)
        qz = mul(q, z)
        prev = plus_bounds(pa(15, z), D.from_succ(l, z, small))
        cap = left(prod2(z), D.times_r(D.discard(O, q, large), zp))
        low = D.bounded_succ(le_le(prev, cap))
        u = mul(q, l)
        t = combine(lift(eq, lambda i: add(qz, i)), flip(pa(2, qz, O, u)),
                  lift(pa(3, qz, O), lambda i: add(i, u)), pa(2, O, qz, u),
                  lift(flip(pa(14, q, z, l)), lambda r: add(O, r)))
        return give(witness(qz), add(z, l), low, t)
    return pair(new, get(tag, l, got))


def scales(prod):
    # Every positive x is met by a marked size in [x,qx).
    x = V(260)
    large, pq = hyp(LT(O, q)), hyp(dy(q))
    pos = proj(pq, 0)

    def exists(y):
        return Bex(z, mul(q, y), AND(LE(y, z), mark(z)))

    def I(y):
        return IF(LT(Z, y), exists(y))
    base = intro(LT(Z, Z), absurd(hyp(LT(Z, Z)), pa(15, Z), exists(Z)))

    def zero(eq):
        e = combine(lift(flip(eq), suc), zero_l(O))
        low = left(flip(e), pa(15, O))
        up = H(flip(combine(lift(e, lambda r: mul(q, r)), pa(10, q))), large)
        return give(exists(suc(x)), O, up, pair(low, mark_one()))

    def nonzero(fp):
        def keep_or_grow(small, both):
            lower, tag = split(both)

            def keep(gt):
                bound = lt_trans(small, D.mul_l(pos, at(D.gt, x)))
                return give(exists(suc(x)), z, bound, pair(D.discard(x, z, gt), tag))

            def grow(eq):
                lt = L(pa(10, z), D.mul_l(proj(proj(tag, 0), 0), large))
                gt = H(pa(12, z, q), L(flip(eq), lt))
                bound = L(lift(eq, lambda i: mul(q, i)), D.mul_l(pos, at(D.gt, x)))
                return give(exists(suc(x)), mul(q, z), bound,
                    pair(D.discard(x, mul(q, z), gt), advance(prod, large, pq, tag)))
            return with_le(lower, keep, grow)
        return get(use(hyp(I(x)), fp), z, keep_or_grow)
    step = intro(LT(Z, suc(x)), caseZero(x, zero, nonzero))
    return gen(q, intros([large.f, pq.f], induction(x, I(x), base, step)))


def target_size():
    return mul(q, twice(T.d))


def select(sc, pos, large, pq, fn):
    d2 = twice(T.d)
    low = twice_pos(twice_pos(pos))
    found = use(at(apply(at(sc, q), large, pq), d2), low)

    def choose_size(up, info):
        ge, tag = split(info)
        big = lt_le(le_lt(use(pa(7, T.d), twice_pos(pos)), add_pos_left(T.d, twice_pos(pos))), ge)

        def half(_, e):
            wide = halve_le(right(flip(e), ge))
            hi = L(flip(e), up)
            return fn(le_lt(D.in_sum(n, n), hi), wide, hi, rw(flip(e), mark, tag))
        return get(is_even(proj(tag, 0), big), n, half)
    return get(found, z, choose_size)


def reduction(sc):
    pos, large, pq = map(hyp, [LT(Z, b), LT(O, q), dy(q)])
    total, dup = map(hyp, T.source())
    lt, hit = T.lifted()
    goal = Bex(n, target_size(), conj(LE(T.d, n), LT(T.t, target_size()), mark(T.t), lt, -hit))

    def assemble(size, wide, hi, tag):
        all_ = T.total_lift(pos, wide, total)
        no = prove_by_contra(hit, T.collision_back(pos, hyp(hit)), hyp(-dup.f))
        return give(goal, n, size, pack(wide, hi, tag, all_, no))
    return gens([b, q], intros([pos.f, large.f, pq.f, total.f, -dup.f], select(sc, pos, large, pq, assemble)))


def products():
    return dy_product(dy_double(), dy_half())


if __name__ == "__main__":
    import sys
    init(sys.argv[2])
    f = {'product': products, 'scales': lambda: scales(products()), 'reduction': lambda: reduction(scales(products()))}
    W.finish(f[sys.argv[1]]())
