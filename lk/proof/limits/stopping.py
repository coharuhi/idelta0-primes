"""A previous rank supplies lower size, and a missing rank at four times the radix supplies upper size."""
from advance_rank import *


def radix(h):
    return suc(suc(h))


def up(h):
    return add(mul(num(4), h), num(6))


def limit(b):
    t = W.O
    for _ in range(14):
        t = mul(num(16), t)
    return add(b, t)


def oldradix(b, h):
    s, x = vv(1042, 2)
    a = radix(h)
    return conj(LE(num(14), h), smooth.dy(a), Bex(s, suc(a), AND(smooth.dy(s), EQ(square(s), a))),
        Bex(x, suc(limit(b)), rank(a, suc(h), h, x)))


def stop(b, h):
    j = up(h)
    return Ball(V(1043), suc(b), -rank(radix(j), suc(j), j, V(1043)))


def prove():
    b, h, s, x, r, k = vv(1040, 6)
    Z, O = W.Z, W.O
    eq, adj, derive = setup_normal()
    U = limit(b)
    size = U
    upper = suc(U)
    goal = Bex(h, upper, AND(oldradix(b, h), stop(b, h)))
    prod = smooth.products()
    one = smooth.dy_one()
    dbl = smooth.dy_double()
    ds = use(at(dbl, twice(O)), use(at(dbl, O), one))
    ds = rw(eq(twice(twice(O)), num(4)), smooth.dy, ds)
    da = rw(eq(square(num(4)), num(16)), smooth.dy, mult(prod, ds, ds))
    pre = apply(at(reuse.copy('advance_rank'), num(16), num(15)), at(D.zgt, num(14)), refl(num(16)), da)
    init, grow = split(pre)
    j = Z
    val = O
    for _ in range(14):
        init = use(at(grow, j, val), init)
        j = suc(j)
        val = mul(num(16), val)
    is_square = Bex(s, suc(num(16)), AND(smooth.dy(s), EQ(square(s), num(16))))
    s0 = give(is_square, num(4), D.bounded_succ(derive(num(4), num(16), pa(5, num(12)))), pair(ds, eq(square(num(4)), num(16))))
    mark = Bex(x, upper, rank(num(16), num(15), num(14), x))
    lval = D.bounded_succ(right(pa(3, val, b), D.in_sum(val, b)))
    seed = pack(pa(15, num(14)), da, s0, give(mark, val, lval, init))

    def cap(h, g):
        tagged = split(g, 4)[3]
        v, w, t = vv(1050, 3)

        def take(lv, record):
            def got(lw, raw):
                def out(lt, res):
                    sm = right(flip(res), right(pa(3, h, mul(suc(h), t)), D.in_sum(h, mul(suc(h), t))))
                    return le_lt(sm, le_lt(D.from_succ(w, v, lw), lv))
                return get(proj(raw, 1), t, out)
            return get(proj(record, 1), w, got)
        return get(tagged, v, take)

    def inv(k):
        return Bex(h, upper, AND(LE(k, h), oldradix(b, h)))
    start = give(inv(Z), j, cap(j, seed), pair(pa(5, j), seed))

    def advance(lh, body):
        ge, good = split(body)
        big, dy, square0, tagged = split(good, 4)
        ng = up(h)
        nxt = radix(ng)
        a = radix(h)
        failure = give(goal, h, lh, pair(good, hyp(stop(b, h))))
        nr = prove_by_contra(stop(b, h), failure, hyp(-goal))
        step = derive(suc(h), ng, pa(5, mul(num(3), h)), pa(5, num(5)))
        g2 = le_le(big, le_le(weak_lt(at(D.gt, h)), step))
        dh = rw(eq(mul(num(4), a), nxt), smooth.dy, mult(prod, ds, dy))

        def choice(ls, data):
            d0, raw = split(data)
            root = twice(s)
            e = combine(eq(square(root), mul(num(4), square(s))), lift(raw, lambda v: mul(num(4), v)), eq(mul(num(4), a), nxt))
            dd = use(at(dbl, s), d0)
            ls0 = right(e, D.factor(proj(dd, 0), root))
            rule = Bex(s, suc(nxt), AND(smooth.dy(s), EQ(square(s), nxt)))
            return give(rule, root, D.bounded_succ(ls0), pair(dd, e))
        square1 = get(square0, s, choice)

        def next0(lx, rx):
            below = lt_le(lx, D.add_r(D.in_sum(b, val), O))
            witness = give(Bex(x, upper, rank(nxt, suc(ng), ng, x)), x, below, rx)
            bigger = pack(g2, dh, square1, witness)
            return give(inv(suc(k)), ng, cap(ng, bigger), pair(le_le(D.add_r(ge, O), step), bigger))
        return get(nr, x, next0)
    step = get(hyp(inv(k)), h, advance)
    exceeded = at(induction(k, inv(k), start, step), upper)
    impossible = get(exceeded, h, lambda lh, data: absurd(lh, proj(data, 0), -EQ(Z, Z)))
    return gen(b, prove_by_contra(-goal, refl(Z), impossible))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
