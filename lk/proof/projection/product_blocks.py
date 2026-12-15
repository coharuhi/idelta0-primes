"""Use the two variance identities to control an aligned product tree."""
from scaled_blocks import *


def anchor(D0):
    return mul(num(8), D0)


def product_noise(n, c, g, e, f, s, D0):
    rate = anchor(D0)
    return mul(n, total([multiply(rate, s, g), multiply(twice(rate), c, e), mul(num(4), f)]))


def product_estimate(n, c, g, e, f, s, D0, p, r, z, j, k, l, m):
    rate = anchor(D0)
    return LE(total([multiply(rate, s, z), k, m]), total([multiply(rate, p, r), j, l, product_noise(n, c, g, e, f, s, D0)]))


def leaf_variance(D0, x, r, i):
    return mul(D0, square_terms(i, twice(x), twice(r)))


def product_identities(s, D0, p, r, z, x, y, j, k, l, m):
    eqs = [EQ(mul(s, z), mul(x, y))]
    for a, b, v, w in [(x, p, j, k), (y, r, l, m)]:
        for i, u in enumerate([v, w]):
            eqs.append(EQ(u, leaf_variance(D0, a, b, i)))
    return eqs


def prove():
    N, A0, n, u, a, c, M, g, e, f, s, D0, p, r = vs = vv(1110, 14)
    d = V(1501)
    z, x, y, j, k, l, m = ys = vv(1510, 7)
    loc = lambda k, d: position(A0, k, d)
    rate = anchor(D0)
    caps = [a, c, c, M, M, M, M]
    fees = [g, e, e, f, f, f, f]
    weight = [mul(rate, s), mul(rate, r), mul(rate, p), W.O, W.O, W.O, W.O]
    const = multiply(rate, p, r)
    cmp = Comparison(n, u, caps, fees, weight, [False, True, True, True, False, True, False], const, loc=loc)
    leaf = every([(d, u), *cmp.indices()], cmp.readings(W.Z, W.O, d, d, ys), conj(*product_identities(s, D0, p, r, *ys)))
    hs = [*clock_terms(N, A0, n, u), *cmp.inputs(), LE(p, c), LE(r, c), leaf]
    *data, pc, rc, init = map(hyp, hs)
    idx = slots0(cmp.indices())
    readings = list(map(hyp, cmp.readings(W.Z, W.O, d, d, ys)))
    prod, x0, x1, y0, y1 = split(apply(many(init, (d, hyp(LT(d, u))), *idx), *readings), 5)
    _, adj, derive = setup_normal()
    # The slack in the leaf inequality is 4D times ((x-p)-(y-r))^2.
    square = P.nonnegative(add(x, r), add(y, p))
    proof = derive(*terms(cmp.inequality(ys)), P.scale(rate, same_le(prod)),
        *[same_le(eq0) for eq0 in (flip(x0), x1, flip(y0), y1)], P.scale(mul(num(4), D0), square))
    test = intro_all([(d, u), *cmp.indices()], intros([f.f for f in readings], proof))
    known = law(previous('block_joint'), N, A0, n, u, const, *caps, *fees, *weight, *data, test)
    root = list(map(hyp, cmp.readings(n, u, W.Z, W.Z, [z, p, r, j, k, l, m])))
    roots = [idx[0], (p, under(pc)), (r, under(rc)), *idx[3:]]
    current = apply(many(known, *roots), *root)
    goal = product_estimate(n, c, g, e, f, s, D0, p, r, z, j, k, l, m)
    out = derive(*terms(goal), current, P.scale(multiply(n, rate, e), P.plus(pc, rc)))
    out = intro_all([cmp.indices()[0], *cmp.indices()[3:]], intros([w.f for w in root], out))
    return gens(vs, intros(hs, out))


if __name__ == '__main__':
    run(prove)
