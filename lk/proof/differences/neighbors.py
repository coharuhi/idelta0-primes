"""One-bit neighbors on a bounded layout, including commutation of their graphs."""
from suffix_tree import *


def declare(path):
    begin(path)
    global n, u, k, y, d, z, l, r, m, w, i, j, t, h, p, q, a, b, Z, O, cap, fee, root, s, v, node
    n, u, k, y, d, z, l, r, m, w, i, j, t, h, p, q, a, b = vv(3620, 18)
    cap, fee, root, s, v, node = vv(3641, 6)
    Z, O = W.Z, W.O


def neighbor(k, y, z):
    d = V(3648)
    return Bex(d, u, AND(loc(k, d), change(u, d, y, z)))


def prove():
    dy0 = hyp(Y.dy(u))
    each, one, different = map(hyp, layout(n, u))

    def edit(a, b):
        return EQ(a, d) if b == Z else R(a, b)
    total, unique = split(proj(use(at(expand.copy('xormask', edit), u), dy0), 0))
    li, lk, ly, lz, ll, lr, lw = map(hyp, [LT(i, n), LT(k, n), LT(y, u), LT(z, u), LT(l, u), LT(r, u), LT(w, u)])

    def build(ld, g):
        def hit(lz, proof):
            body = give(neighbor(k, y, z), d, ld, pair(proj(g, 1), proof))
            return give(Bex(z, u, neighbor(k, y, z)), z, lz, body)
        return get(inst(total, y, ly), z, hit)
    available = intro_all([(k, n), (y, u)], get(inst(each, k, lk), d, build))

    def once0(ld, data):
        reverse = symmetric(u, d, y, z, proj(data, 1))
        return give(neighbor(k, z, y), d, ld, pair(proj(data, 0), reverse))
    x0 = hyp(neighbor(k, y, z))
    back = intro_all([(k, n), (y, u), (z, u)], intro(x0.f, get(x0, d, once0)))

    def twice0(ld, g):
        def more(lh, h0):
            eq = apply(many(one, (k, lk), (d, ld), (h, lh)), proj(g, 0), proj(h0, 0))
            changed = rw(flip(eq), lambda t: change(u, t, y, l), proj(h0, 1))
            return apply(many(unique, (y, ly), (z, lz), (l, ll)), proj(g, 1), changed)
        return get(hyp(neighbor(k, y, l)), h, more)
    single = intro_all([(k, n), (y, u), (z, u), (l, u)], intros([x0.f, neighbor(k, y, l)], get(x0, d, twice0)))
    comm = expand.copy('commute', lambda a, b: EQ(a, h) if b == Z else R(a, b))

    def square(ld, g):
        def first(lh, aa):
            def last(lt, bb):
                eq = apply(many(one, (i, li), (h, lh), (t, lt)), proj(aa, 0), proj(bb, 0))
                adjusted = rw(flip(eq), lambda t: change(u, t, z, r), proj(bb, 1))
                edge = apply(at(comm, u, d, y, z, l, r), proj(g, 1), proj(aa, 1), adjusted)
                return give(neighbor(k, l, r), d, ld, pair(proj(g, 0), edge))
            return get(hyp(neighbor(i, z, r)), t, last)
        return get(hyp(neighbor(i, y, l)), h, first)
    same = intro_all([(k, n), (i, n), (y, u), (z, u), (l, u), (r, u)], intros(
                 [x0.f, neighbor(i, y, l), neighbor(i, z, r)], get(x0, d, square)))
    return gens([n, u], intros([dy0.f, *layout(n, u)], pack(available, single, back, same)))


if __name__ == '__main__':
    declare(sys.argv[1])
    W.finish(prove())
