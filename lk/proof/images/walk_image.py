"""The image under the projected endpoint is exactly the union of the affine hits of the sections."""
from projection_action import *
from images import image0


def initial(x, r):
    return literal(207, [x], r)


def next_point(q, W0, M, D0, l, x, z):
    y = V(1840)
    return Bex(y, mul(q, M), AND(initial(x, y), projection(q, W0, M, D0, l, y, z)))


def function(b, N, f):
    x, y, z = vv(1841, 3)
    return AND(Ball(x, twice(b), Bex(y, N, f(x, y))), every([(x, twice(b)), (y, N), (z, N)], [f(x, y), f(x, z)], EQ(y, z)))


def hit_word(b, s, i, M, D0, c, w, z):
    u = V(1844)
    return Bex(u, M, AND(image0(initial, b, s, i, address(M, u, c)), stage(w, D0, z, u)))


def hit_label(b, s, i, M, W0, D0, c, l, z):
    a, h = vv(655, 2)
    w = V(605)
    found = Bex(w, W0, AND(hit_word(b, s, i, M, D0, c, w, z), rem(W0, c, a, h, w)))
    return Bex(a, W0, Bex(h, W0, AND(EQ(l, address(W0, a, h)), AND(EQ(h, h), found))))


def prove():
    b, q, W0, M, D0, s, i, l, z, c, u, w, a, h, y, x, r, d, v = vv(1850, 19)
    Z, O = W.Z, W.O
    N, K = mul(q, M), square(W0)
    hs = [LT(Z, W0), LT(Z, M), *assumptions(W0, M, D0)]
    ps = list(map(hyp, hs))
    av, one = split(apply(at(reuse.copy('projection_action'), q, W0, M, D0), *ps))
    ll, lz, lc = map(hyp, [LT(l, K), LT(z, M), LT(c, q)])

    def point(x, z):
        return next_point(q, W0, M, D0, l, x, z)
    old = hyp(function(b, N, initial))
    total, same0 = split(old)
    x0, y0, z0 = vv(1841, 3)
    lx = hyp(LT(x0, twice(b)))

    def assign(lr, first):
        def assign0(ly, second):
            return intro_exists(Bex(y0, M, point(x0, y0)), [(y, ly), (r, lr)], pair(first, second))
        return get(many(av, (l, ll), (r, lr)), y, assign0)
    exists = get(inst(total, x0, lx), r, assign)

    def unique(lr, first, ld, second):
        a0, b0 = split(first)
        a1, b1 = split(second)
        eq = apply(many(same0, (x0, lx), (r, lr), (d, ld)), a0, a1)
        data = rw(flip(eq), lambda i: projection(q, W0, M, D0, l, i, z0), b1)
        return apply(many(one, (l, ll), (r, lr), (y0, hyp(LT(y0, M))), (z0, hyp(LT(z0, M)))), b0, data)
    f, g = map(hyp, [point(x0, y0), point(x0, z0)])
    cmp = get(f, r, lambda *xs: get(g, d, lambda *ys: unique(*xs, *ys)))
    func = pair(intro_all([(x0, twice(b))], exists), intro_all([(x0, twice(b)), (y0, M), (z0, M)], intros([f.f, g.f], cmp)))
    assert func.f == function(b, M, point)
    child = intro(old.f, intro_all([(l, K)], func))

    def event(c):
        return hit_label(b, s, i, M, W0, D0, c, l, z)
    actual = image0(point, b, s, i, z)

    def direct(la, lh, data):
        ident, rest = split(data)

        def decoded(lw, info):
            hit, residue = split(info)
            code0 = intro_exists(code(W0, c, l, w), [(a, la), (h, lh)], pair(ident, residue))

            def at_hit(lu, mark):
                src, read = split(mark)
                idx = address(M, u, c)
                lt = apply_size(q, M, c, u, lc, lu, le_lt(pa(5, u), lu))
                inside = intro_exists(projection(q, W0, M, D0, l, idx, z), [(c, lc), (u, lu), (w, lw)], pack(refl(idx), code0, read))

                def get0(lx, ly, facts):
                    edge, lo, hi, pos = split(facts, 4)
                    dest = give(point(x, z), idx, lt, pair(pos, inside))
                    return intro_exists(actual, [(x, lx), (y, ly)], pack(edge, lo, hi, dest))
                return wrap_ex(src, [x, y], get0)
            return get(hit, u, at_hit)
        return get(proj(rest, 1), w, decoded)
    forward = wrap_ex(hyp(event(c)), [a, h], direct)
    all0 = intro_all([(c, q)], intro(event(c), forward))

    def back(lx, ly, entry):
        edge, lo, hi, last = split(entry, 4)

        def pull(lr, pair0):
            start, proj0 = split(pair0)

            def extract(lc, lu, lw, record):
                eq0, label, hit = split(record, 3)
                val = rw(eq0, lambda p: initial(x, p), start)
                early = intro_exists(image0(initial, b, s, i, address(M, u, c)), [(x, lx), (y, ly)], pack(edge, lo, hi, val))
                event0 = give(hit_word(b, s, i, M, D0, c, w, z), u, lu, pair(early, hit))

                def digits(la, lh, data):
                    ident, reduce = split(data)
                    found = Bex(V(605), W0, AND(hit_word(b, s, i, M, D0, c, V(605), z), rem(W0, c, a, h, V(605))))
                    result = intro_exists(event(c), [(a, la), (h, lh)], pack(ident, refl(h), give(found, w, lw, pair(event0, reduce))))
                    return give(Bex(c, q, event(c)), c, lc, result)
                return wrap_ex(label, [a, h], digits)
            return wrap_ex(proj0, [c, u, w], extract)
        return get(last, r, pull)
    reverse = intro(actual, wrap_ex(hyp(actual), [x, y], back))
    out = gens([s, i], intro_all([(l, K), (z, M)], pair(all0, reverse)))
    return gens([b, q, W0, M, D0], pair(intros(hs, child), out))


def apply_size(q, M, c, u, lc, lu, pm):
    return lt_le(D.under(M, address(M, u, c), pm, c, u, lu, refl(address(M, u, c)))[1],
                 right(pa(12, M, q), D.times_l(pm, D.discard(c, q, lc))))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
