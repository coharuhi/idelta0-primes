"""One fixed root, with masked leaves and a common flip at every level."""
from indexed import *
from advance import or1, or2


def salt(i, X, T):
    def join(a, b):
        return add(mul(add(a, b), add(a, b)), a)
    return R(join(i, join(X, T)), W.O)


def masked(n, z, X, T, x):
    return graph(n, lambda k: salt(k, X, T), z, x)


def for_mask(name):
    x, t = vv(2395, 2)

    def replace(a, b):
        return salt(a, x, t) if b == W.Z else R(a, b)
    return gens([x, t], expand.copy(name, replace))


def prove():
    h, b, u, r, n, c, word, L0, B = vv(2290, 9)
    Z, O = W.Z, W.O
    k, z, X, t = vv(1550, 4)
    v = V(1560)
    a, s = vv(1570, 2)
    d, y, x, j, g, w, p = vv(2370, 7)
    params = [*A.pars, h, b, u, r, n, c, word, L0]
    required, theorem = open0(at(reuse.copy('indexed'), *params), 14)
    dn, each, total, unique, leaf, root0, sibling = split(theorem, 7)
    bound = hyp(LT(c, B))

    def pre(k, z):
        return AND(LE(k, L0), LT(z, n))

    def valid(k, x, v):
        raw = end(end(at(total, k, x).f))
        return W.sub(cut_bex(raw), W.expr[raw][1], v)

    def seen(k, z, X, t, v):
        e = V(2359)
        return Bex(e, n, AND(masked(n, z, X, t, e), valid(k, e, v)))

    def get0(k, z, X, t, v):
        ok = pre(k, z)
        return conj(LE(v, c), IF(ok, seen(k, z, X, t, v)), IF(-ok, EQ(v, Z)))
    move = for_mask('commute')
    take, one = split(proj(use(at(for_mask('xormask'), X, t, n), dn), 0))

    def choose0(k, z, X, t, v, data, ok):
        return use(proj(proj(data, 1), 0), ok)
    guard = pre(k, z)

    def fill(ok):
        lk, lz = split(ok)

        def new(lx, masked0):
            def got(lv, graph0):
                data = give(seen(k, z, X, t, v), x, lx, pair(masked0, graph0))
                true = pack(D.from_succ(v, c, lv), intro(ok.f, data), intro(-ok.f, absurd(ok, hyp(-ok.f), EQ(v, Z))))
                return give(Bex(v, B, get0(k, z, X, t, v)), v, le_lt(D.from_succ(v, c, lv), bound), true)
            return get(apply(at(total, k, x), lk, lx), v, got)
        return get(inst(take, z, lz), x, new)

    def empty(no):
        true = pack(pa(5, c), intro(guard, absurd(no, hyp(guard), seen(k, z, X, t, Z))), intro(-guard, refl(Z)))
        return give(Bex(v, B, get0(k, z, X, t, v)), Z, le_lt(pa(5, c), bound), true)
    all_ = gens([k, z, X, t], by_cases(guard, fill, empty))

    def val(v):
        return hyp(get0(k, z, X, t, v))
    upper = gens([k, z, X, t], intro_all([(a, B)], intro(val(a).f, proj(val(a), 0))))

    def checked(ok):
        lk, lz = split(ok)

        def common(lx, g1, lj, g2):
            eq = apply(many(one, (z, lz), (x, lx), (j, lj)), proj(g1, 0), proj(g2, 0))
            b = rw(flip(eq), lambda p: valid(k, p, s), proj(g2, 1))
            return apply(at(unique, k, x, a, s), lk, proj(g1, 1), b)
        q = [choose0(k, z, X, t, v, val(v), ok) for v in (a, s)]
        return get(q[0], x, lambda l, f: get(q[1], j, lambda ll, ff: common(l, f, ll, ff)))

    def default(no):
        u, v = [use(split(val(r), 3)[2], no) for r in (a, s)]
        return trans(u, flip(v))
    single = gens([k, z, X, t], intro_all([(a, B), (s, B)], intros([val(a).f, val(s).f], by_cases(guard, checked, default))))
    lz, lx, ly = [hyp(LT(q, n)) for q in (z, x, y)]
    m = hyp(masked(n, z, X, t, x))

    def pick(k, z, lk, lz, x, lx, v, raw, hit):
        def read0(lj, data):
            eq = apply(many(one, (z, lz), (j, lj), (x, lx)), proj(data, 0), hit)
            return rw(eq, lambda u: valid(k, u, v), proj(data, 1))
        return get(choose0(k, z, X, t, v, raw, pair(lk, lz)), j, read0)
    leafval = hyp(get0(Z, z, X, t, v))
    first = pick(Z, z, pa(5, L0), lz, x, lx, v, leafval, m)
    leaves = gens([z, X, t, x, v], intros([lz.f, lx.f, m.f, leafval.f], use(at(inst(leaf, x, lx), v), first)))

    def constant(lp, q):
        graph0 = hyp(get0(L0, z, X, t, v))
        raw = choose0(L0, z, X, t, v, graph0, pair(pa(15, L0), lz))

        def evaluate(lx, data):
            return use(at(inst(q, x, lx), v), proj(data, 1))
        result = gens([z, X, t, v], intros([lz.f, graph0.f], get(raw, x, evaluate)))
        # Retain the unmasked characterization of the root.
        both = pair(q, result)
        return give(Bex(p, suc(c), both.f), p, lp, both)
    root = get(root0, p, constant)
    lk, ld = hyp(LT(k, L0)), hyp(LT(d, n))
    place = hyp(read(word, k, d))
    flip0 = hyp(change(n, d, z, y))
    val0 = hyp(get0(k, z, X, t, v))
    val1 = hyp(get0(k, y, X, t, a))
    val2 = hyp(get0(suc(k), z, X, t, s))

    def pair0(lx, g1, lw, g2):
        hit, old = split(g1)
        other, new = split(g2)
        together = apply(at(move, X, t, n, d, z, y, x, w), flip0, hit, other)
        parent = pick(suc(k), z, D.discard(k, L0, lk), lz, x, lx, s, val2, hit)
        return apply(at(sibling, k, d, x, w, v, a, s), lk, ld, place, lx, lw, together, old, new, parent)
    raw0 = choose0(k, z, X, t, v, val0, pair(weak_lt(lk), lz))
    raw1 = choose0(k, y, X, t, a, val1, pair(weak_lt(lk), ly))
    local = get(raw0, x, lambda l, f: get(raw1, w, lambda ll, ff: pair0(l, f, ll, ff)))
    law = gens([k, d, z, y, X, t, v, a, s], intros([lk.f, ld.f, place.f, lz.f, ly.f, flip0.f, val0.f, val1.f, val2.f], local))
    return gens([*params, B], intros([*required, bound.f], pack(dn, each, all_, upper, single, leaves, root, law)))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(prove())
