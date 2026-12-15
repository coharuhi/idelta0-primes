"""Compose one step eight times by squaring. A block multiplies the dyadic clock by 2^256."""
from signed_decay import *
from raised import grow_dy, grow_product, growth_le
from polybase import dyadic, dbl


def rate():
    return num(255)


def weight():
    return suc(rate())


def seq(s, d, v):
    return tagged(290 + s, [d], v)


def pair_of(d, x, y):
    return [seq(0, d, x), seq(1, d, y)]


def at_each(cap, d, test):
    x, y = vv(1350, 2)
    return every(ran([x, y], suc(cap)), pair_of(d, x, y), test(x, y))


def available_at(cap, d):
    t = V(1352)
    return AND(*(Bex(t, suc(cap), seq(s, d, t)) for s in [0, 1]))


def next_at(cap, E, d):
    x, y, r, s = vs = vv(1350, 4)
    h = [*pair_of(d, x, y), *pair_of(twice(d), r, s)]
    return every(ran(vs, suc(cap)), h, contraction(rate(), E, x, y, r, s))


def schedule(B, cap, E):
    d = V(1354)
    step = IF(LE(twice(d), B), next_at(cap, E, d))
    return every([(d, suc(B))], [dy(d)], AND(available_at(cap, d), step))


def invariant(cap, q, M, E, d, i):
    return at_each(cap, d, lambda x, y: block(rate(), q, M, E, i, x, y))


def scaled(cap, q, M, E, d):
    return at_each(cap, d, lambda x, y: weighted(q, M, E, x, y))


def apply_pair(pr, cap, d, x, y):
    idx = ran([x, y], suc(cap))
    return apply(many(pr, *slots0(idx)), *map(hyp, pair_of(d, x, y)))


def intro_pair(cap, d, x, y, proof):
    return intro_all(ran([x, y], suc(cap)), intros(pair_of(d, x, y), proof))


def prove():
    B, cap, E, M, q = vs = vv(1355, 5)
    d, i = vv(1360, 2)
    x, y, r, s = vv(1350, 4)
    hs = schedule(B, cap, E)
    known = hyp(hs)
    scalar = at(previous('signed_decay'), rate(), q, M, E)

    def prop(d, i):
        return invariant(cap, q, M, E, d, i)
    dd = hyp(dy(d))
    old = hyp(prop(d, i))
    factor = twice(W.O)
    length = W.O
    short = hyp(LE(mul(factor, d), B))
    fits = left(Y.prod2(d), short)
    limits = le_le(D.in_sum(d, d), fits)
    avail, transition = split(law(known, d, under(limits), dd))
    step = use(transition, fits)

    def take(lx, hx, ly, hy):
        first = [(x, lx), (y, ly)]
        h0 = apply(many(old, *first), hx, hy)
        last = ran([r, s], suc(cap))
        moved = apply(many(step, *first, *slots0(last)), hx, hy, *map(hyp, pair_of(twice(d), r, s)))
        feed = split(at(scalar, i, x, y, r, s), 4)[2]
        return apply(feed, h0, moved)
    a, b = split(avail)
    p = get(a, x, lambda lx, hx: get(b, y, lambda ly, hy: take(lx, hx, ly, hy)))
    result = intro_pair(cap, twice(d), r, s, p)
    # Rebind the two output variables to the common record names.
    result = intro_pair(cap, twice(d), x, y, apply_pair(result, cap, twice(d), x, y))
    direct = rw(flip(Y.prod2(d)), lambda t: prop(t, suc(i)), result)
    theorem = gens([d, i], intros([dd.f, short.f, old.f], direct))
    prod = Y.products()
    df = dbl(W.O, Y.dy_one())
    for k in range(8):
        new = mul(factor, factor)
        high = hyp(LE(mul(new, d), B))
        top = left(pa(11, factor, factor, d), high)
        half = mul(factor, d)
        room = le_le(D.factor(proj(df, 0), half), top)
        mid = law(theorem, d, i, dd, room, old)
        endpoint = law(theorem, half, add(i, length), mult(prod, df, dd), top, mid)
        end = rw(flip(pa(11, factor, factor, d)), lambda t: prop(t, add(add(i, length), length)), endpoint)
        end = rw(pa(2, i, length, length), lambda j: prop(mul(new, d), j), end)
        theorem = gens([d, i], intros([dd.f, high.f, old.f], end))
        df = mult(prod, df, df)
        factor, length = new, twice(length)
    high = hyp(LE(mul(factor, d), B))
    prev = hyp(scaled(cap, q, M, E, d))
    start = apply_pair(prev, cap, d, x, y)
    feed = split(at(scalar, W.Z, x, y, r, s), 4)
    begin = intro_pair(cap, d, x, y, use(feed[1], start))
    end = law(theorem, d, W.Z, dd, high, begin)
    point = mul(factor, d)
    fixed = rw(setup_normal()[0](add(W.Z, length), weight()), lambda t: prop(point, t), end)
    close = use(feed[3], apply_pair(fixed, cap, point, x, y))
    result = intro_pair(cap, point, x, y, close)
    return gens(vs, intro(hs, gens([d], intros([dd.f, high.f, prev.f], result))))


if __name__ == '__main__':
    run(prove)
