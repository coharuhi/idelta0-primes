"""Simultaneous induction on a numbered mask and the aligned block width."""
from block_flip import *
from index_order import position, numbering


def pulse(i, t):
    return tagged(298, [i, t], W.Z)


def advance_clock(n, u, F=pulse, loc=mask_at):
    k, t = vv(1297, 2)
    return every([(k, n), (t, u)], [dy(t), loc(k, t), LE(twice(t), u), F(k, t)], F(suc(k), twice(t)))


def clock_terms(N, A0, n, u, F=R):
    return [*numbering(N, A0, F), LE(u, N), position(A0, n, u, F)]


def prove():
    N, A0, n, u = vs = vv(1270, 4)
    k, t = vv(1297, 2)

    def loc(k, t):
        return position(A0, k, t)
    hs = [*clock_terms(*vs), pulse(W.Z, W.O), advance_clock(n, u, pulse, loc)]
    unit, full, one, step, room, last0, base, advance = map(hyp, hs)
    du, ln, slot = split(last0, 3)
    pa0 = le_lt(pa(5, n), ln)
    order = proj(law(previous('index_order'), N, A0, pa0, unit, full, one, step), 0)
    check = proj(law(order, u, under(room), n, ln, last0), 1)

    def prop(k):
        return Bex(t, suc(u), AND(loc(k, t), pulse(k, t)))

    def invariant(k):
        return IF(LE(k, n), prop(k))
    start = give(prop(W.Z), W.O, under(use(pa(7, u), proj(du, 0))), pair(pack(Y.dy_one(), pa0, unit), base))
    prior = hyp(invariant(k))
    fit = hyp(LE(suc(k), n))
    lk = lt_le(at(D.gt, k), fit)

    def take(lt, data):
        old, earlier = split(data)
        dt, lk0, cell = split(old, 3)
        same = hyp(EQ(t, u))
        fail = law(one, u, under(room), k, lk0, n, ln, rw(same, lambda a: R(k, a), cell), slot)
        small = with_le(last_le(lt), lambda h: h, lambda e: reject(L(fail, lk), LT(t, u)))
        double = spacing(t, u, dt, du, small)
        cell0 = law(step, t, lt_le(small, room), k, lk0, dt, cell)
        result = law(advance, k, lk, t, small, dt, old, double, earlier)
        return give(prop(suc(k)), twice(t), under(double), pair(pair(dbl(t, dt), cell0), result))
    next0 = get(use(prior, weak_lt(lk)), t, take)
    finish = use(at(induction(k, invariant(k), intro(LE(W.Z, n), start), intro(fit.f, next0)), n), pa(15, n))

    def read(lt, data):
        known, out = split(data)
        dt, li, cell = split(known, 3)

        def fail(sm):
            return reject(law(check, t, sm, n, li, dt, cell), pulse(n, u))
        return with_le(last_le(lt), fail, lambda e: rw(e, lambda w: pulse(n, w), out))
    return gens(vs, intros(hs, get(finish, t, read)))


if __name__ == '__main__':
    run(prove)
