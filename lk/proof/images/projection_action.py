"""A label induces a total, single-valued projection on q consecutive sections of size M."""
from reverse_word import *


def projection(q, W0, M, D0, l, x, y):
    c, u, w = vv(1820, 3)
    return Bex(c, q, Bex(u, M, Bex(w, W0, conj(EQ(x, address(M, u, c)), code(W0, c, l, w), stage(w, D0, y, u)))))


def action_laws(q, W0, M, D0):
    l, x, y, z = vv(1823, 4)
    idx = [(l, square(W0)), (x, mul(q, M))]

    def goal(y):
        return projection(q, W0, M, D0, l, x, y)
    return [every(idx, [], Bex(y, M, goal(y))), every([*idx, (y, M), (z, M)], [goal(y), goal(z)], EQ(y, z))]


def prove():
    q, W0, M, D0, c, u, w, d, v, r = vv(1830, 10)
    l, x, y, z = vv(1823, 4)
    hs = [LT(W.Z, W0), LT(W.Z, M), *assumptions(W0, M, D0)]
    pw, pm, *rest = map(hyp, hs)
    rev = apply(at(reuse.copy('reverse_word'), W0, M, D0), *rest)
    decode = reuse.copy('unpack_label')
    split0 = proj(use(at(decode, M), pm), 0)
    labels = proj(use(at(decode, W0), pw), 1)
    K, N = square(W0), mul(q, M)
    ll, lx, ly, lz = map(hyp, [LT(l, K), LT(x, N), LT(y, M), LT(z, M)])

    def point(y):
        return projection(q, W0, M, D0, l, x, y)

    def make(lu, lc, eq0):
        def read(lw, word):
            def get_y(ly, hit):
                return intro_exists(Bex(y, M, point(y)), [(y, ly), (c, lc), (u, lu), (w, lw)], pack(eq0, word, hit))
            return get(inst(proj(inst(rev, w, lw), 0), u, lu), y, get_y)
        return get(inst(proj(at(labels, c), 0), l, ll), w, read)
    av = wrap_ex(inst(at(split0, q), x, lx), [u, c], make)

    def compare(lc, lu, lw, yes, ld, lv, lr, no):
        e, h, f = split(yes, 3)
        e0, h0, f0 = split(no, 3)
        eu, ec = same(M, x, pm, u, c, lu, e, v, d, lv, e0)
        b = rw(flip(ec), lambda i: code(W0, i, l, r), h0)
        eqw = apply(many(proj(at(labels, c), 1), (l, ll), (w, lw), (r, lr)), h, b)
        moved = rw(flip(eqw), lambda w: stage(w, D0, z, u), rw(flip(eu), lambda a: stage(r, D0, z, a), f0))
        return apply(many(proj(inst(rev, w, lw), 1), (u, lu), (y, ly), (z, lz)), f, moved)
    f, g = hyp(point(y)), hyp(point(z))
    one = wrap_ex(f, [c, u, w], lambda *xs: wrap_ex(g, [d, v, r], lambda *ys: compare(*xs, *ys)))
    idx = [(l, K), (x, N)]
    out = pair(intro_all(idx, av), intro_all([*idx, (y, M), (z, M)], intros([f.f, g.f], one)))
    assert out.f == AND(*action_laws(q, W0, M, D0))
    return gens([q, W0, M, D0], intros(hs, out))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
