"""One definable family of all the shifted signed terms, with a mask for every distinct pair."""
from pair_columns import *
import pair_columns as PC, shifted_masks as SM, fourlanes as L


def initialize(path):
    SM.start_pairs(path)
    global count, q, n, u, Z, O, comp, cap, e, root, y, I, J, p, s, a, b, mask, ls, rs, gs
    count, u = vv(3780, 2)
    Z, O = W.Z, W.O
    q = twice(twice(count))
    n = twice(add(count, twice(O)))
    comp, e, root = vv(3796, 3)
    cap = suc(comp)
    I, J, p, s, a, b = vv(892, 6)
    y = V(3303)
    mask = V(820)
    ls, rs, gs = vv(940, 5), vv(945, 5), vv(950, 5)
    L.one, L.two, L.count = O, twice(O), count
    PC.I, PC.J, PC.p, PC.s, PC.a, PC.b = I, J, p, s, a, b
    PC.q, PC.cap, PC.u, PC.y, PC.mask = q, cap, u, y, mask


def raw(vs, y, a, b):
    i, p, r, t, l = vs
    args = [add(count, p), suc(t), l, r, add(i, p)]
    return W.sub(SM.expr(args, y, a, b), SM.u, u)


def signed(i, y, a, b):
    g = AND(L.label(i, *gs), raw(gs, y, a, b))
    for j, d in reversed(L.bounds(gs)):
        g = Bex(j, d, g)
    return g


def args0(vs):
    return [(x, hyp(LT(x, b))) for x, b in L.bounds(vs)]


def pick(i, li, vs, lab):
    def assign(y, a, b, g):
        return intro_exists(signed(i, y, a, b), args0(vs), pair(lab, g))
    return assign


def take(unique, i, li, vs, lab):
    def at0(y, a, b, g):
        def read(*items):
            *limits, data = items
            label, test = split(data)
            # Specialize the uniqueness at the witnesses before moving to the selected coordinates.
            same = apply(many(unique, (i, li), *list(zip(gs, limits)), *args0(vs)), label, lab)
            out = test
            fresh = list(gs)
            for k, eq in enumerate(split(same, 5)):
                out = rw(eq, lambda t: raw(fresh[:k] + [t] + fresh[k + 1:], y, a, b), out)
                fresh[k] = vs[k]
            return out
        return wrap_ex(g, gs, read)
    return at0


def supply(proof, limits):
    for t in limits:
        proof = cut(t, proof)
    return proof


def prove():
    host = at(reuse.copy('label_masks'), count, u, comp, e, root)
    pre, host = elims(host, 8)
    labels, law = split(host)
    exist, unique, inject = split(labels, 3)
    ly, li = hyp(LT(y, u)), hyp(LT(I, q))
    # Evaluate the same label twice. The first pair graph is total and single valued.
    def properties(*info):
        *limits, lab = info
        xs = list(zip(ls, limits))
        both = apply(many(law, (I, li), (I, li), *xs, *xs), lab, lab)
        ready, same, *_ = split(both, 5)
        form = pick(I, li, ls, lab)
        read = take(unique, I, li, ls, lab)

        def done(lp, ls0, f):
            goal = Bex(p, cap, Bex(s, cap, signed(I, y, p, s)))
            return intro_exists(goal, [(p, lp), (s, ls0)], form(y, p, s, f))
        total = wrap_ex(inst(ready, y, ly), [p, s], done)
        bs = bounds([p, s, a, b], cap)
        gs0 = [signed(I, y, p, s), signed(I, y, a, b)]
        terms = [read(y, *args, hyp(g)) for args, g in zip([(p, s), (a, b)], gs0)]
        eq = apply(many(same, (y, ly), *[(v, hyp(LT(v, t))) for v, t in bs]), *terms)
        return supply(pair(total, intro_all(bs, intros(gs0, eq))), limits)
    initial = wrap_ex(inst(exist, I, li), ls, properties)
    total, one = [intro_all([(I, q), (y, u)], pr) for pr in split(initial)]
    i, j = V(838), V(3822)
    li, lj, neq = hyp(LT(i, q)), hyp(LT(j, q)), hyp(-EQ(j, i))
    goal = sign(i, j, signed)

    def map_mask(lab1, lab2, lem):
        def select(lm, raw0):
            z, t, r, d = vv(825, 4)
            bs = [(z, u), (t, u), (r, cap), (d, cap)]
            hit = hyp(change(u, mask, z, t))

            def move(i, li, vs, g, pr, odd):
                assign = pick(i, li, vs, g)
                read = take(unique, i, li, vs, g)
                src = hyp(signed(i, z, r, d))
                fixed = read(z, r, d, src)
                row = many(pr, *[(s, hyp(LT(s, b))) for s, b in bs])
                new = apply(row, hit, fixed)
                result = assign(t, d, r, new) if odd else assign(t, r, d, new)
                return intro_all(bs, intros([hit.f, src.f], result))

            def direction(k):
                h1, h2 = split(hyp(W.expr[raw0.f][k + 1]))
                done = pair(move(i, li, ls, lab1, h1, not k), move(j, lj, rs, lab2, h2, k))
                return or2(W.expr[goal][1], done) if k else or1(done, W.expr[goal][2])
            return give(Bex(mask, u, goal), mask, lm, cases(raw0, direction(0), direction(1)))
        return get(lem, mask, select)

    def left0(*x):
        *lx, lab1 = x

        def right0(*z):
            *lz, lab2 = z
            data = apply(many(law, (i, li), (j, lj), *zip(ls, lx), *zip(rs, lz)), lab1, lab2)
            return supply(map_mask(lab1, lab2, use(split(data, 5)[-1], neflip(neq))), [*lx, *lz])
        return wrap_ex(inst(exist, j, lj), rs, right0)
    found = wrap_ex(inst(exist, i, li), ls, left0)
    parity = intro_all([(i, q), (j, q)], intro(neq.f, found))
    assert [g.f for g in [total, one, parity]] == [*standard(signed), needed(signed)]
    return gens([count, u, comp, e, root], intros(pre, pack(total, one, parity)))


if __name__ == '__main__':
    initialize(sys.argv[1])
    W.finish(prove())
