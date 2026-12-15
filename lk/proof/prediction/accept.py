"""An accepting transcript can be extended by one write at its new top."""
from common import *
import row as Q
import smooth as S


def init(path, decoder=None):
    global B, L, Z, O, two, bitvar, c, t, i, u, v, pr, func
    Q.init(path, decoder)
    B, L, Z, O, two = Q.B, Q.L, Q.Z, Q.O, Q.two
    bitvar, c, t, i, u, v = map(V, range(431, 437))
    pr = hyp(Q.closed())
    func = hyp(Q.functional())


def region(k, p, x):
    return AND(LE(mul(k, p), x), LT(x, mul(k, suc(p))))


def low(k, p, x):
    return LT(x, add(mul(twice(k), p), k))


def bit(k, x):
    return Bex(bitvar, suc(x), AND(region(twice(k), bitvar, x), low(k, bitvar, x)))


def branch(k, x, a, b):
    flag = bit(k, x)
    return AND(IF(flag, Q.entry(a, O, b)), IF(-flag, Q.entry(a, two, b)))


def edge(a, k, x):
    return Bex(u, B, Bex(v, B, conj(Q.entry(a, twice(k), u), Q.entry(a, k, v), branch(k, x, u, v))))


def trace(a, k, x):
    return Ball(t, k, IF(S.dy(t), edge(a, t, x)))


def accept(k, state, x):
    return Bex(c, B, conj(Q.entry(c, k, state), Q.entry(c, O, Z), trace(c, k, x)))


def agree(y, z):
    return AND(IF(y, z), IF(z, y))


def at_bit(k, x, a, b, left):
    return bit(k, x) if left else -bit(k, x), Q.entry(a, O if left else two, b)


def choice(k, x, a, b, flag, val, left):
    goal = branch(k, x, a, b)
    fail = absurd(flag, hyp(-flag.f), Q.entry(a, two if left else O, b))
    p, q = intro(flag.f, val), intro(-flag.f, fail)
    out = pair(p, q) if left else pair(q, p)
    assert out.f == goal
    return out


def base():
    # E(1,u,x) iff u=0. Only the two cases 0 and 1 will be used.
    x, s, a = map(V, range(440, 443))
    ls = hyp(LT(s, B))
    l1 = lt_trans(Q.one_le, at(D.gt, L))

    def found(la, data):
        r, z, _ = split(data, 3)
        return Q.same(func, a, O, la, l1, Q.d1, s, Z, ls, Q.pB, r, z)
    acc = accept(O, s, x)
    fwd = get(hyp(acc), a, found)

    def made(la, body):
        dt = hyp(S.dy(t))
        bad = use(pa(7, t), proj(dt, 0))
        out = absurd(hyp(LT(t, O)), bad, edge(a, t, x))
        tr = gen(t, intros([LT(t, O), dt.f], out))
        r = proj(body, 0)
        return give(acc, a, la, pack(r, rw(hyp(EQ(s, Z)), lambda w: Q.entry(a, O, w), r), tr))
    back = get(Q.update(pr, Z, O, s, Q.pB, l1, Q.d1, ls), a, made)
    return gen(x, gen(s, intro(ls.f, pair(intro(acc, fwd), intro(EQ(s, Z), back)))))


def copied(trace, kept, a, b, k, x, dk):
    s, t0, t1 = map(V, range(444, 447))
    lt, ds = map(hyp, [LT(s, k), S.dy(s)])
    low = apply(at(Q.order, s, k), ds, dk, lt)

    def transport(l0, l1, data):
        d, e, br = split(data, 3)
        high = lt_trans(lt, add_pos_left(k, proj(dk, 0)))
        upper = le_lt(low, add_pos_left(k, proj(dk, 0)))
        val = Q.preserved(kept, twice(s), upper, use(at(Q.dbl, s), ds), t0, l0, d)
        nxt = Q.preserved(kept, s, high, ds, t1, l1, e)
        return intro_exists(edge(b, s, x), [(t0, l0), (t1, l1)], pack(val, nxt, br))
    result = wrap_ex(use(inst(trace, s, lt), ds), [t0, t1], transport)
    return gen(s, intros([lt.f, ds.f], result))


def recurrence(left):
    # Only existence of an accepting row is recorded, never a unique output.
    k, x, a, b, y, z, m, n = map(V, range(450, 458))
    flag, val = at_bit(k, x, a, b, left)
    hyps = [S.dy(k), LT(twice(k), suc(L)), LT(a, B), LT(b, B), flag, val]
    dk, lk, la, lb, flag, val = map(hyp, hyps)
    d2 = use(at(Q.dbl, k), dk)
    up = add_pos_left(k, proj(dk, 0))
    k1 = lt_trans(up, lk)
    lo = accept(k, b, x)
    hi = accept(twice(k), a, x)

    def drop(ly, data):
        root, zero, tr = split(data, 3)

        def final(lm, ln, bits):
            orig, nxt, split_ = split(bits, 3)
            eq = Q.same(func, y, twice(k), ly, lk, d2, m, a, lm, la, orig, root)
            got = use(proj(split_, 0 if left else 1), flag)
            out = rw(eq, lambda s: Q.entry(s, O if left else two, n), got)
            coord = O if left else two
            bound = lt_trans(Q.one_le, at(D.gt, L)) if left else D.bounded_succ(Q.two_le)
            unique = Q.same(func, a, coord, la, bound, Q.d1 if left else Q.d2, n, b, ln, lb, out, val)
            current = rw(unique, lambda w: Q.entry(y, k, w), nxt)
            shorter = gen(t, intro(LT(t, k), inst(tr, t, lt_trans(hyp(LT(t, k)), up))))
            return give(lo, y, ly, pack(current, zero, shorter))
        return wrap_ex(use(inst(tr, k, up), dk), [m, n], final)

    def append(ly, info):
        prev, zero, tr = split(info, 3)

        def changed(lz, body):
            root, kept = split(body)
            first = le_lt(use(pa(7, k), proj(dk, 0)), up)
            start = Q.preserved(kept, O, first, Q.d1, Z, Q.pB, zero)
            mid = Q.preserved(kept, k, up, dk, b, lb, prev)
            prior = copied(tr, kept, y, z, k, x, dk)
            last = intro_exists(edge(z, k, x), [(a, la), (b, lb)], pack(root, mid, choice(k, x, a, b, flag, val, left)))
            dt, lt = map(hyp, [S.dy(t), LT(t, twice(k))])

            def greater(gt):
                return absurd(lt, apply(at(Q.order, k, t), dk, dt, gt), edge(z, t, x))
            step = tri(t, k, lambda l: use(inst(prior, t, l), dt),
                     lambda e: rw(flip(e), lambda w: edge(z, w, x), last), greater)
            full = gen(t, intros([lt.f, dt.f], step))
            return give(hi, z, lz, pack(root, start, full))
        return get(Q.update(pr, y, twice(k), a, ly, lk, d2, la), z, changed)
    answer = pair(intro(hi, get(hyp(hi), y, drop)), intro(lo, get(hyp(lo), y, append)))
    return gens([k, x, a, b], intros(hyps, answer))


if __name__ == "__main__":
    import sys
    init(sys.argv[1])
    conclusions = pack(base(), recurrence(True), recurrence(False))
    W.finish(gens([B, L], intros(Q.numeric() + [func.f, pr.f], conclusions)))
