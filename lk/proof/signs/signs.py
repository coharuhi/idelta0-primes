"""Hadamard matches reindexed by the even field words."""
from parity import *
from curves import take, formula, read, realize, nzsum, bindwords


def match(q, u, v, t):
    a, b = V(1130), V(1131)
    return bindwords(q, [a, b], conj(graph(q, '*', u, t, a), graph(q, '*', v, t, b), agree_bits(a, b)))


def linear(q, u, v, t, z):
    return formula(q, times(plus(u, v), t), z)


def prove():
    q, c, u, v, t, s, z, w, i = vv(1100, 9)
    hs = [field(q), parity(q), LT(c, q), EQ(twice(c), q)]
    h = prior(q, hyp(field(q)))

    def d(t):
        return times(plus(u, v), t)

    def row(t, z):
        return linear(q, u, v, t, z)

    def total(p):
        a, b = p.arg(d(t))
        return give(Bex(z, q, row(t, z)), a, b, realize(p, d(t), a, refl(a)))

    def unique(p, e, f):
        return trans(flip(read(p, d(t), z, e)), read(p, d(t), w, f))

    def solve(p, neq):
        inv, unit = p.inverse(plus(u, v), nzsum(p, u, v, neq))
        a = times(inv, z)
        val = p.via(times(plus(u, v), a), p.vary('*', unit, z), z)
        r, l = p.arg(a)
        return give(Bex(t, q, row(t, z)), r, l, realize(p, d(r), z, val, alias={r: a}))

    def unique2(p, neq, e, f):
        val = trans(read(p, d(t), z, e), flip(read(p, d(s), z, f)))
        return p.cancel(plus(u, v), t, s, nzsum(p, u, v, neq), val)

    def diagonal(p):
        r = times(u, t)
        a = p.val(r)
        same = intro(S.even(a), hyp(S.even(a)))
        return intro_exists(match(q, u, u, t), p.args(r, r), pack(p.graph(r), p.graph(r), pair(same, same)))

    def sign(p, info):
        # Equality of signs iff (u+v)t is even.
        exp = times(u, t)
        alt = times(v, t)
        a, b = p.val(exp), p.val(alt)
        y = plus(exp, alt)
        cert = use(many(hyp(parity(q)), *p.args(exp, alt, y)), p.graph(y))
        eq = trans(flip(read(p, d(t), z, info)), p.eq(d(t), y))
        yes, no = split(rw(flip(eq), lambda x: par(a, b, x), cert))
        even = use(yes, hyp(S.even(z)))
        output = intro_exists(match(q, u, v, t), p.args(exp, alt), pack(p.graph(exp), p.graph(alt), even))
        j, k = vv(1132, 2)

        def same(lj, lk, g):
            g1, g2, bits = split(g, 3)

            def val(term, r, lr, old):
                _, x, _ = term
                return apply(many(h['*u'], *p.args(x, t, term), (r, lr)), p.graph(term), old)
            f = rw(flip(val(exp, j, lj, g1)), lambda w: agree_bits(w, k), bits)
            return use(no, rw(flip(val(alt, k, lk, g2)), lambda w: agree_bits(a, w), f))
        reverse = wrap_ex(hyp(match(q, u, v, t)), [j, k], same)
        return pair(intro(S.even(z), output), intro(match(q, u, v, t), reverse))

    def even_words():
        # Both maps between [c] and the even elements are explicit.
        half = hyp(EQ(twice(c), q))
        valid = H(half, twice_lt(hyp(LT(i, c))))
        into = intro_all([(i, c)], pair(valid, put_even(refl(twice(i)))))
        goal = Bex(i, c, EQ(twice(i), z))

        def find(_, eq):
            small = H(flip(half), L(flip(eq), hyp(LT(z, q))))

            def fail(le):
                return absurd(small, plus_bounds(le, le), goal)
            return tri(i, c, lambda lt: give(goal, i, lt, eq), lambda e: fail(same_le(flip(e))),
                       lambda gt: fail(weak_lt(gt)))
        onto = get(hyp(S.even(z)), i, find)
        return pair(into, intro_all([(z, q)], intro(S.even(z), onto)))

    def bijection(total, solve, uniq, invuniq, sign, even):
        # Restrict the full permutation to the matching rows.
        neq = hyp(-EQ(u, v))
        lt = lambda x: (x, hyp(LT(x, q)))
        uv = [lt(u), lt(v)]

        def input(t, i):
            return row(t, twice(i))

        def mapped(a):
            return Bex(i, c, input(a, i))
        li = hyp(LT(i, c))
        valid, positive = split(inst(proj(even, 0), i, li))
        out = use(many(solve, *uv, (twice(i), valid)), neq)
        back = apply(many(invuniq, *uv, (twice(i), valid), lt(t), lt(s)), neq, hyp(input(t, i)), hyp(input(s, i)))

        def get_result(lz, g):
            odd = use(proj(many_sign(lz, g), 1), hyp(match(q, u, v, t)))
            exists = use(inst(proj(even, 1), z, lz), odd)
            return get(exists, i, lambda l, e: give(mapped(t), i, l, rw(flip(e), lambda y: row(t, y), g)))

        def many_sign(lz, g):
            return use(many(sign, *uv, lt(t), (z, lz)), g)
        forwards = get(many(total, *uv, lt(t)), z, get_result)
        rev = use(proj(use(many(sign, *uv, lt(t), (twice(i), valid)), hyp(input(t, i))), 0), positive)
        reverse = get(hyp(mapped(t)), i, lambda l, g: cut(l, cut(g, rev)))
        out1 = intro_all([(t, q)], pair(intro(match(q, u, v, t), forwards), intro(mapped(t), reverse)))
        out2 = intro_all([(i, c)], pair(out, intro_all([(t, q), (s, q)],
                    intros([input(t, i), input(s, i)], back))))
        j = V(1109)
        lj = hyp(LT(j, c))
        lv = proj(inst(proj(even, 0), j, lj), 0)
        eq = apply(many(uniq, *uv, lt(t), (twice(i), valid), (twice(j), lv)), hyp(input(t, i)), hyp(input(t, j)))
        out3 = intro_all([(t, q), (i, c), (j, c)], intros([input(t, i), input(t, j)], doubled_eq(i, j, eq)))
        return intro_all([(u, q), (v, q)], intro(neq.f, pack(out1, out2, out3)))
    tot = take(q, h, [u, v, t], total)
    det = take(q, h, [u, v, t, z, w], unique, [row(t, z), row(t, w)])
    inv = take(q, h, [u, v, z], solve, [-EQ(u, v)])
    inj = take(q, h, [u, v, z, t, s], unique2, [-EQ(u, v), row(t, z), row(s, z)])
    diag = take(q, h, [u, t], diagonal)
    rel = take(q, h, [u, v, t, z], sign, [row(t, z)])
    even = even_words()
    all_ = pack(diag, bijection(tot, inv, det, inj, rel, even), tot, det, inv, inj, rel, even)
    return gens([q, c], intros(hs, all_))


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(prove())
