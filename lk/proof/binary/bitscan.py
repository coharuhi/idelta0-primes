"""One bit per dyadic place is sufficient for all partial parities of a bounded prescription."""
from polybase import *


def test(i):
    return R(i, W.Z)


def prove():
    x, y, t, u = vv(2632, 4)
    i = V(2630)
    O, Z = W.O, W.Z

    def prop(t):
        return Bex(x, twice(t), scan(test, t, x))

    def initial(p):
        yes = p.f == test(O)
        v = O if yes else Z
        lv = at(D.gt, O) if yes else twice_pos(pa(6))
        low, high, _, _ = split(law(previous('bitappend'), O, Z, Y.dy_one(), pa(6)), 4)
        head = both_true(rw(Y.zero_l(O), lambda z: bit(O, z), high), p) if yes else both_false(low, p)
        di = hyp(dy(i))
        stop = use(pa(7, i), proj(di, 0))
        body = absurd(hyp(LT(i, O)), stop, iff(bit(twice(i), v), xor(bit(i, v), test(twice(i)))))
        return give(prop(O), v, lv, pair(head, intro_all([(i, O)], intro(di.f, body))))

    def extend(k, dk, prior):
        h = twice(k)
        pk = proj(dk, 0)
        kh = add_pos_left(k, pk)
        dh = dbl(k, dk)

        def take(lx, data):
            low, high, lh, kept = split(law(previous('bitappend'), h, x, dh, lx), 4)
            last = xor(bit(k, x), test(h))

            def install(p):
                yes = p.f == last
                v = add(x, h) if yes else x
                lv = lh if yes else lt_trans(lx, add_pos_left(h, proj(dh, 0)))

                def before(j, lj, dj):
                    return reflect(law(kept, j, lj, dj)) if yes else same_bit(bit(j, x))
                one = le_lt(use(pa(7, k), pk), kh)
                head = join(before(O, one, Y.dy_one()), proj(data, 0))
                di = hyp(dy(i))
                li = hyp(LT(i, h))

                def old(lt):
                    here = law(proj(data, 1), i, lt, di)
                    change = xor_lift(before(i, li, di), same_bit(test(twice(i))))
                    return join(before(twice(i), twice_lt(lt), dbl(i, di)), here, reflect(change))

                def fresh(e):
                    end = both_true(high, p) if yes else both_false(low, p)
                    change = xor_lift(before(k, kh, dk), same_bit(test(h)))
                    return rw(e, lambda a: iff(bit(twice(a), v), xor(bit(a, v), test(twice(a)))), join(end, reflect(change)))
                pre = prove_by_contra(LT(k, i), li, spacing(k, i, dk, di, hyp(LT(k, i))))
                steps = intro_all([(i, h)], intro(di.f, with_le(pre, old, lambda e: fresh(flip(e)))))
                return give(prop(h), v, lv, pair(head, steps))
            return by_cases(last, install, install)
        return get(prior, x, take)
    exists = dyadic(t, prop, by_cases(test(O), initial, initial), extend)

    def unique(k):
        return chain(scan(test, k, x), scan(test, k, y), iff(bit(k, x), bit(k, y)))

    def close(k, f):
        a, b = hyp(scan(test, k, x)), hyp(scan(test, k, y))
        return intros([a.f, b.f], f(a, b))

    def next_step(k, dk, ih):
        le = D.in_sum(k, k)

        def step(a, b):
            old = apply(ih, restrict_trace(a, k, twice(k), le), restrict_trace(b, k, twice(k), le))
            return join(prevstep(a, k, dk), xor_lift(old, same_bit(test(twice(k)))), reflect(prevstep(b, k, dk)))
        return close(twice(k), step)
    base = close(O, lambda a, b: join(proj(a, 0), reflect(proj(b, 0))))
    single = gens([x, y], dyadic(t, unique, base, next_step))
    dt = hyp(dy(t))
    a = hyp(scan(test, t, x))
    out = parity_at(test, t)

    def read(_, p):
        other, yes = split(p)
        return use(proj(law(single, x, y, t, dt, a, other), 1), yes)

    def store(ly, other):
        yes = use(proj(law(single, x, y, t, dt, a, other), 0), hyp(bit(t, x)))
        return give(out, y, ly, pair(other, yes))
    value0 = equiv(out, bit(t, x), get(hyp(out), y, read), get(law(exists, t, dt), y, store))
    value_law = gens([t, x], intros([dt.f, a.f], value0))

    def atone(_, info):
        return join(law(value_law, O, x, Y.dy_one(), info), proj(info, 0))

    def atnext(_, info):
        upper = law(value_law, twice(t), x, dbl(t, dt), info)
        lower = law(value_law, t, x, dt, restrict_trace(info, t, twice(t), D.in_sum(t, t)))
        return join(upper, prevstep(info, t, dt), xor_lift(reflect(lower), same_bit(test(twice(t)))))
    first = get(law(exists, O, Y.dy_one()), x, atone)
    step = gen(t, intro(dt.f, get(law(exists, twice(t), dbl(t, dt)), x, atnext)))
    return pack(first, step, exists, value_law)


if __name__ == '__main__':
    main(prove)
