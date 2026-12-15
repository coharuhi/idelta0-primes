"""A pointwise implication for successive endpoints implies every required coverage statement."""
from walk_image import *


def later(l, x, z):
    return literal(208, [l, x], z)


def propagation(b, q, W0, M, D0):
    l, x, r, z = vv(1870, 4)
    return every([(l, square(W0)), (x, twice(b)), (r, mul(q, M)), (z, M)],
                 [initial(x, r), projection(q, W0, M, D0, l, r, z)], later(l, x, z))


def prove():
    b, q, W0, M, D0, s, i, c, l, z, x, y, r = vv(1880, 13)
    ll, lz, lc = map(hyp, [LT(l, square(W0)), LT(z, M), LT(c, q)])
    claim = at(proj(at(reuse.copy('walk_image'), b, q, W0, M, D0), 1), s, i)
    image = proj(many(claim, (l, ll), (z, lz)), 0)
    hit = hyp(hit_label(b, s, i, M, W0, D0, c, l, z))
    pre = use(inst(image, c, lc), hit)
    match = hyp(propagation(b, q, W0, M, D0))
    goal = image0(lambda x, z: later(l, x, z), b, s, i, z)

    def send(lx, ly, data):
        edge, lo, hi, source = split(data, 4)

        def tap(lr, proof):
            val = apply(many(match, (l, ll), (x, lx), (r, lr), (z, lz)), *split(proof))
            return intro_exists(goal, [(x, lx), (y, ly)], pack(edge, lo, hi, val))
        return get(source, r, tap)
    value = wrap_ex(pre, [x, y], send)
    dest = intro_all([(z, M), (c, q), (l, square(W0))], intro(hit.f, value))
    a0, h0 = vv(1591, 2)
    k = V(1311)
    fresh = [(k, M), (a0, q), (h0, square(W0))]
    renamed = intro_all(fresh, many(dest, *[(a, hyp(LT(a, limit))) for a, limit in fresh]))
    return gens([b, q, W0, M, D0], intro(match.f, gens([s, i], renamed)))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
