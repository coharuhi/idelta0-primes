"""Nonnegative components of every signed difference, with exact oddness and suffix laws."""
from neighbors import *


def start(path):
    declare(path)
    global n, u, k, y, d, z, l, r, m, w, i, j, t, h, p, q, a, b, Z, O, cap, fee, root, s, v, node
    n, u, k, y, d, z, l, r, m, w, i, j, t, h, p, q, a, b = vv(3620, 18)
    cap, fee, root, s, v, node = vv(3641, 6)
    Z, O = W.Z, W.O


def components(k, y, p, q):
    j = V(3649)
    return AND(normalized(k, y, p), Bex(j, u, AND(neighbor(k, y, j), normalized(k, j, q))))


def difference_rules():
    first = Ball(k, n, Ball(y, u, Bex(p, cap, Bex(q, cap, components(k, y, p, q)))))
    app = [(k, n), (y, u), (p, cap), (q, cap)]
    second = every([*app, (a, cap), (b, cap)], [components(k, y, p, q), components(k, y, a, b)], AND(EQ(p, a), EQ(q, b)))
    odd = every([*app, (z, u)], [neighbor(k, y, z), components(k, y, p, q)], components(k, z, q, p))
    stable = every([*app, (i, n), (z, u)], [LT(i, k), neighbor(i, y, z), components(k, y, p, q)], components(k, z, p, q))
    local = every([*app, (a, cap)], [components(k, y, p, q), normalized(suc(k), y, a)], pairlaw(a, p, q, fee))
    return [first, second, odd, stable, local]


def prove():
    assumptions = [Y.dy(u), *layout(n, u), *rules(entry)]
    src = apply(at(reuse.copy('suffix_tree'), n, u, cap, fee, root), *map(hyp, assumptions))
    total, equal, step, top, first, masked = split(src, 6)
    have, unique, reverse, square = split(apply(at(reuse.copy('neighbors'), n, u), *map(hyp, assumptions[:4])), 4)

    def rename(raw, bs):
        terms = list(zip(vv(3651, len(bs)), bs))
        return intro_all(terms, many(raw, *[(k, hyp(LT(k, b))) for k, b in terms]))
    masked = rename(masked, [suc(n), n, u, u, u, cap, cap])
    square = rename(square, [n, n, u, u, u, u])
    step = rename(step, [n, u, u, u, cap, cap, cap])
    lk, li, ly, lz, lp, lq, la, lb = map(hyp, [LT(k, n), LT(i, n), LT(y, u), LT(z, u), LT(p, cap), LT(q, cap), LT(a, cap), LT(b, cap)])
    low = lt_trans(lk, at(D.gt, n))

    def create(k, y, p, q, f, z, lz, near, g):
        target = components(k, y, p, q)
        return pair(f, give(-W.expr[-target][2], z, lz, pair(near, g)))

    def build(lz, near):
        def available(lp, f):
            def both0(lq, g):
                goal = Bex(p, cap, Bex(q, cap, components(k, y, p, q)))
                return intro_exists(goal, [(p, lp), (q, lq)], create(k, y, p, q, f, z, lz, near, g))
            return get(many(total, (k, low), (z, lz)), q, both0)
        return get(many(total, (k, low), (y, ly)), p, available)
    complete = intro_all([(k, n), (y, u)], get(many(have, (k, lk), (y, ly)), z, build))
    app = [(k, n), (y, u), (p, cap), (q, cap)]
    vals = hyp(components(k, y, p, q))
    other = hyp(components(k, y, a, b))

    def point(l, ll, a0, la0, b0, lb0, g, h):
        return apply(many(equal, (k, low), (l, ll), (a0, la0), (b0, lb0)), g, h)

    def single(lz, g):
        def compare(ll, h0):
            eq = apply(many(unique, (k, lk), (y, ly), (z, lz), (l, ll)), proj(g, 0), proj(h0, 0))
            value = rw(flip(eq), lambda s: normalized(k, s, b), proj(h0, 1))
            return point(z, lz, q, lq, b, lb, proj(g, 1), value)
        return get(proj(other, 1), l, compare)
    together = pair(point(y, ly, p, lp, a, la, proj(vals, 0), proj(other, 0)), get(proj(vals, 1), z, single))
    single0 = intro_all([*app, (a, cap), (b, cap)], intros([vals.f, other.f], together))
    near = hyp(neighbor(k, y, z))

    def flip0(ll, data):
        eq = apply(many(unique, (k, lk), (y, ly), (z, lz), (l, ll)), near, proj(data, 0))
        value = rw(flip(eq), lambda s: normalized(k, s, q), proj(data, 1))
        rev = use(many(reverse, (k, lk), (y, ly), (z, lz)), near)
        return create(k, z, q, p, value, y, ly, rev, proj(vals, 0))
    odd = intro_all([*app, (z, u)], intros([near.f, vals.f], get(proj(vals, 1), l, flip0)))

    def fix(y, ly, z, lz, near, p, lp, data):
        def pick(ld, d0):
            def choose0(lb, val):
                row = many(masked, (k, low), (i, li), (d, ld), (y, ly), (z, lz), (p, lp), (b, lb))
                eq = apply(row, hyp(LT(i, k)), *split(d0), data, val)
                return rw(flip(eq), lambda s: normalized(k, z, s), val)
            return get(many(total, (k, low), (z, lz)), b, choose0)
        return get(near, d, pick)
    earlier = hyp(neighbor(i, y, z))
    left0 = fix(y, ly, z, lz, earlier, p, lp, proj(vals, 0))

    def transfer(ll, second):
        def extend(lr, extra):
            row = many(square, (k, lk), (i, li), (y, ly), (l, ll), (z, lz), (r, lr))
            moved = apply(row, proj(second, 0), earlier, extra)
            other = fix(l, ll, r, lr, extra, q, lq, proj(second, 1))
            return create(k, z, p, q, left0, r, lr, moved, other)
        return get(many(have, (i, li), (l, ll)), r, extend)
    stable = intro_all([*app, (i, n), (z, u)], intros([LT(i, k), earlier.f, vals.f], get(proj(vals, 1), l, transfer)))
    parent = hyp(normalized(suc(k), y, a))

    def price(lz, raw):
        def selected(ld, g):
            row = many(step, (k, lk), (d, ld), (y, ly), (z, lz), (a, la), (p, lp), (q, lq))
            return apply(row, *split(g), parent, proj(vals, 0), proj(raw, 1))
        return get(proj(raw, 0), d, selected)
    local = intro_all([*app, (a, cap)], intros([vals.f, parent.f], get(proj(vals, 1), z, price)))
    post = [complete, single0, odd, stable, local]
    assert [g.f for g in post] == difference_rules()
    return gens([n, u, cap, fee, root], intros(assumptions, pack(src, *post)))


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(prove())
