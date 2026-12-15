"""Pay the storage guards of 2^17 consecutive block applications."""
from actual import *


def square(x):
    return mul(x, x)


def up(x, k):
    for _ in range(k):
        x = square(x)
    return x


def pos2(p):
    return L(pa(9, D.data(p)[1]), D.mul_l(p, p))


def sq_strict(h, pa_, pb):
    return lt_trans(D.mul_lt(h, pa_), D.mul_l(pb, h))


def repeat(x, z, d):
    for _ in range(1 << d):
        z = mul(x, z)
    return z


def explicit_at(p, f, t):
    # Avoid generator recursion through a spine of 131072 multiplications.
    # The independent checker performs the substitution itself.
    _, a, body = W.expr[-p.f]
    i = W.line('ex', W.identity(f), a, body, t)
    return Fact(f, p.ctx, W.line('cut', p.n, i, p.f))


def bridge(H, d):
    z = V(1910)

    def term(k, t):
        return EQ(repeat(H, t, k), mul(up(H, k), t))
    p = gen(z, refl(mul(H, z)))
    for k in range(d):
        partial = repeat(H, z, k)
        r = up(H, k)
        a = explicit_at(p, term(k, partial), partial)
        b = explicit_at(p, term(k, z), z)
        # a, then substitution only in the second factor.
        # Avoid traversing the entire left-hand side in the writer.
        def link_long(e, f):
            x, y = D.data(e)
            _, z0 = D.data(f)
            if y == z0:
                return e
            assert y == D.data(f)[0] and e.f != f.f
            u = V(1920)
            body = EQ(x, u)
            q = W.line('eq', u, y, z0, body)
            return cut(f, cut(e, Fact(EQ(x, z0), frozenset({e.f, f.f}), q)))
        v = lift(b, lambda t: mul(r, t))
        step = link_long(link_long(a, v), flip(pa(11, r, r, z)))
        p = gen(z, step)
    return lambda t: explicit_at(p, term(d, t), t)


def start(path):
    init(path)
    smooth.Z, smooth.O = W.Z, W.O
    smooth.a, smooth.c, smooth.k = vs(240, 3)
    ranks.Z, ranks.O = W.Z, W.O


def frame(h, B, U, m):
    ranks.h, ranks.B, ranks.U, ranks.m = h, B, U, m
    return ranks.conditions()


def section(d=17):
    assert d >= 6
    h, B, U, m, q, N, K = vs(1900, 7)
    params = frame(h, B, U, m)
    facts = list(map(hyp, params))
    ph = hyp(LT(W.Z, h))
    pq = hyp(LE(q, up(h, d - 6)))
    boundN = hyp(LE(N, up(q, 6)))
    boundK = hyp(LE(K, up(q, 8)))
    # q^64 <= h^(2^d) and q^256 <= h^(2^(d+2)).
    low = pq
    limits = []
    for j in range(8):
        low = prod_bound(low, low)
        limits.append(low)
    length = le_le(boundN, limits[5])
    cost = le_le(boundK, limits[7])
    hB = lt_trans(facts[0], D.H(flip(facts[1]), at(D.gt, m)))
    ph0, pb0 = ph, proj(facts[2], 0)
    rights = []
    for j in range(d + 3):
        rights.append(D.factor(ph0, D.data(ph0)[1]))
        hB = sq_strict(hB, ph0, pb0)
        ph0, pb0 = pos2(ph0), pos2(pb0)
    # h^(2^d) * K <= h^(2^(d+2))^2 < B^(2^(d+3)).
    major = le_le(rights[d], rights[d + 1])
    fit = le_lt(prod_bound(major, cost), hB)
    fg = bridge(h, d)
    lx = trans(fg(W.O), pa(10, up(h, d)))
    actual_height = right(flip(lx), length)
    actual_room = L(flip(fg(K)), fit)
    guards = gens([N, K], intros([boundN.f, boundK.f], pair(actual_room, actual_height)))
    # One square lemma is applied repeatedly. Height is unchanged.
    lemma = reuse.copy('square')
    r, w, b = B, U, m
    for _ in range(d + 3):
        facts = split(apply(at(lemma, h, r, w, b), *facts), 4)
        b = add(mul(r, b), b)
        r, w = square(r), square(w)
    one = le_lt(use(pa(7, h), ph), facts[0])
    strict = lt_trans(one, D.H(flip(facts[1]), at(D.gt, b)))
    content = pack(*facts, strict, guards)
    r0, u0, b0 = vs(1930, 3)
    post = AND(LT(repeat(h, K, d), r0), LE(N, repeat(h, W.O, d)))
    both0 = All([N, K], chain(boundN.f, boundK.f, post))
    result = conj(*frame(h, r0, u0, b0), LT(W.O, r0), both0)
    # Existentially export the enlarged word parameters.
    for var in [b0, u0, r0]:
        result = E(var, result)
    data = []
    for var, value in [(r0, r), (u0, w), (b0, b)]:
        data.append((result, value))
        result = W.sub(W.expr[result][2], var, value)
    for f, t in reversed(data):
        content = choose(f, t, content)
    return gens([h, B, U, m, q], intros([*params, ph.f, pq.f], content))


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(section(int(sys.argv[2])))
