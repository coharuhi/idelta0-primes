"""Supply the full short-count frame, standard walk label radix, and ample headroom for the scale."""
from synchronized import *
from precision import power


def family(b, h, m):
    a = radix(h)
    q = radix(up(h))
    high = rep(h, 17)
    B = rep(a, 20)
    U = rep(limit(b), 20)
    s, v, d = vv(1084, 3)
    return [LT(h, m), EQ(B, suc(m)), smooth.dy(B), Bex(v, suc(U), rank(B, m, h, v)), LT(W.O, B), LT(W.Z, h),
        LE(num(12), q), smooth.dy(q), Bex(s, suc(q), AND(smooth.dy(s), EQ(square(s), q))),
        LE(square(q), high), LE(rep(q, 16), high),
        Ball(d, suc(rep(q, 18)), LT(mul(high, mul(power(q, 10), d)), B))]


def prove():
    b, h, m, x, s, v, d = vv(1080, 7)
    a = radix(h)
    q = radix(up(h))
    B = rep(a, 20)
    high = rep(h, 17)
    U = rep(limit(b), 20)
    Z, O = W.Z, W.O
    hs = oldradix(b, h)
    big, dy, squared, available = split(hyp(hs), 4)
    pa0 = proj(dy, 0)
    eq, adj, derive = setup_normal([B])
    prod = smooth.products()
    dB = grow_dy(prod, dy, 20)
    pB = proj(dB, 0)
    wide = grow_le(pa0, 20)
    ph = lt_le(at(D.zgt, num(13)), big)
    low = derive(num(12), q, P.scale(num(4), big), pa(5, num(52)))
    dbl = smooth.dy_double()
    dq = rw(eq(twice(twice(a)), q), smooth.dy, use(at(dbl, twice(a)), use(at(dbl, a), dy)))
    pq = proj(dq, 0)

    def root(_, data):
        ds, e = split(data)
        value = twice(s)
        new = combine(eq(square(value), mul(num(4), square(s))), lift(e, lambda a: mul(num(4), a)), eq(mul(num(4), a), q))
        dd = use(at(dbl, s), ds)
        small = right(new, D.factor(proj(dd, 0), value))
        return give(Bex(s, suc(q), AND(smooth.dy(s), EQ(square(s), q))), value, D.bounded_succ(small), pair(dd, new))
    newroot = get(squared, s, root)
    qlow = derive(q, square(h), P.scale(h, big), P.scale(num(10), big), pa(5, num(132)))
    label = growth_le(qlow, 16)
    q2 = le_le(grow_le(L(pa(9, q), D.mul_l(pq, pq)), 15), label)
    _, adj2, _ = setup_normal([q])
    q10 = power(q, 10)
    cast = pa(15, q10)
    for k in range(10, 16):
        cast = le_le(cast, adj2(D.factor(pq, power(q, k)), power(q, k), power(q, k + 1)))
    q16 = power(q, 16)
    upto = le_le(grow_le(lt_le(pq, grow_le(pq, 4)), 12), label)
    smallq = le_le(cast, upto)
    # H*q^10 <= H^2 <= a^(2^18) < a^(2^19)
    large = rep(a, 19)
    phigh = lt_le(ph, grow_le(ph, 17))
    ha = weak_lt(lt_trans(at(D.gt, h), at(D.gt, suc(h))))
    ah = le_le(P.scale(high, smallq), growth_le(ha, 18))
    den = rep(a, 18)
    denpos = lt_le(pa0, grow_le(pa0, 18))
    enough = lt_le(at(D.gt, O), le_le(AC.derive(twice(O), a, pa(5, h)), grow_le(pa0, 18)))
    less = le_lt(ah, L(pa(10, den), D.mul_l(denpos, enough)))
    qa = le_le(qlow, growth_le(ha, 1))
    cap = le_le(D.from_succ(d, rep(q, 18), hyp(LT(d, suc(rep(q, 18))))), growth_le(qa, 18))
    loss = L(pa(11, high, q10, d), le_lt(P.scale(mul(high, q10), cap), D.mul_lt(less, lt_le(pa0, grow_le(pa0, 19)))))
    budget = intro_all([(d, suc(rep(q, 18)))], loss)
    print("sizes", W.proofs, flush=True)
    target = Bex(m, B, conj(*family(b, h, m)))
    rank0 = reuse.copy('raised')

    def advance(m, e):
        base = flip(trans(pa(3, m, O), e))
        prior = derive(suc(h), m, wide, same_le(base))
        shorter = lt_le(at(D.gt, h), prior)
        pm = le_lt(pa(5, h), shorter)
        lift0 = apply(at(rank0, h, limit(b), m), dy, base, pm, dB)
        wanted = Bex(v, suc(U), rank(B, m, h, v))

        def prepare(lx, rx):
            found = use(inst(lift0, x, lx), rx)

            def final(lv, r):
                lim = le_le(D.from_succ(v, rep(x, 20), lv), growth_le(D.from_succ(x, limit(b), lx), 20))
                return give(wanted, v, D.bounded_succ(lim), r)
            return get(found, v, final)
        have = get(available, x, prepare)
        required = pack(shorter, base, dB, have, lt_le(enough, grow_le(denpos, 2)), ph, low, dq, newroot, q2, label, budget)
        return give(target, m, H(flip(base), at(D.gt, m)), required)
    return gens([b, h], intro(hs, smooth.gap_le(O, B, m, use(pa(7, B), pB), advance)))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
