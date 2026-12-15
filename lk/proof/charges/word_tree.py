"""Average a short list of tests on common edges. Keep the original padded count at level zero."""
from word_data import *


def prove():
    n, u, w, s, e = vv(2410, 5)
    Z, O = W.Z, W.O
    hs = [*guards(w, s), guards(w, O)[6], LT(Z, u), family(n, u, w, s, e)]
    *fr, unit, pos, trees = map(hyp, hs)
    cap = suc(s)

    def edge0(k, y, l, r):
        return AND(EQ(l, y), across(u, k, y, r))

    def translate(t, v):
        tag, args = locate(t)
        if tag == 22 and len(args) == 4:
            return edge0(*args)
        if tag == 25 and len(args) == 3:
            k, y, j = args
            return node(j, k, y, v)
        return R(t, v)
    rename = lambda v: v + 474 if v in (3406, 3407) else v
    source = law(expand.copy('summed_tree', translate, rename), *frame(), w, s, n, u, e, *fr, pos)
    j, x, v, t = vv(3402, 4)
    k, y, l, r, a, b = vv(3302, 6)
    lj = hyp(LT(j, w))
    available, single, branch, top, leaf = split(inst(trees, j, lj), 5)
    locations = [(k, suc(n)), (y, u)]

    def total(k, lk, y, ly):
        goal = Bex(x, cap, node(j, k, y, x))
        return get(many(available, (k, lk), (y, ly)), x, lambda lx, p: give(goal, x, lx, p))
    ly = hyp(LT(y, u))
    full = intro_all([*locations, (j, w)], total(k, hyp(LT(k, suc(n))), y, ly))
    idx = [*locations, (j, w), (v, cap), (t, cap)]
    one = intro_all(idx, many(single, *slots0(locations), *slots0(idx[-2:])))
    p0, a0, b0 = vs = vv(3460, 3)
    d = V(2415)
    grid = [(k, n), (y, u), (l, u), (r, u)]
    values = [node(j, suc(k), y, p0), node(j, k, l, a0), node(j, k, r, b0)]
    pivot, other = split(hyp(edge0(k, y, l, r)))

    def step(ld, raw):
        parent, left, right = map(hyp, values)
        left = rw(pivot, lambda i: node(j, k, i, a0), left)
        call = many(branch, (k, hyp(LT(k, n))), (d, ld), (y, ly), (r, hyp(LT(r, u))), *slots0(ran(vs, cap)))
        return apply(call, *split(raw), parent, left, right)
    local = intro_all(grid, intro(edge0(k, y, l, r), intro_all([(j, w), *ran(vs, cap)], intros(values, get(other, d, step)))))
    highest = intro_all([(j, w), (y, u), (a, cap), (b, cap)], many(top, (y, ly), *slots0(ran([a, b], cap))))
    all1, branch1, one1, top1 = split(apply(source, full, one, local, highest), 4)
    # Transfer to the flip layout used by the conditional-difference theorem.
    k, y, d, z, *_, p, q, a, b = vv(3622, 16)
    root = V(2416)
    C = mul(w, s)
    big = suc(C)
    T = aggregate(w, s)
    ly = hyp(LT(y, u))
    records = rules(n, u, C, mul(w, e), root, mask_at, T)

    def take(la, g):
        return give(Bex(a, big, T(k, y, a)), a, la, g)
    grid = [(k, suc(n)), (y, u)]
    all2 = intro_all(grid, get(many(all1, *slots0(grid)), a, take))
    one2 = intro_all([*grid, *ran([a, b], big)], many(one1, *slots0([*grid, *ran([a, b], big)])))
    levels = [(k, n), (d, u), (y, u), (z, u), *ran([p, a, b], big)]
    neigh = give(across(u, k, y, z), d, hyp(LT(d, u)), pair(hyp(mask_at(k, d)), hyp(change(u, d, y, z))))
    apply1 = many(branch1, *slots0([(k, n), (y, u), (y, u), (z, u), *ran([p, a, b], big)]))
    step2 = intro_all(levels, intros([mask_at(k, d), change(u, d, y, z)], use(apply1, pair(refl(y), neigh))))
    lr = hyp(LT(root, big))
    source0 = hyp(T(n, Z, root))
    tr = apply(many(top1, (y, ly), (a, hyp(LT(a, big))), (root, lr)), hyp(T(n, y, a)), source0)
    top2 = intro_all([(y, u), (a, big)], intro(T(n, y, a), tr))
    assert [g.f for g in (all2, one2, step2, top2)] == records
    choices = many(all2, (n, at(D.gt, n)), (Z, pos))
    # Every old count reading yields a node of the same summed tree at the leaf.
    def substitute(t, v):
        tag, args = locate(t)
        if tag == 230 and len(args) == 1:
            return hit(args[0], y)
        if tag == 231 and len(args) == 1:
            return node(args[0], Z, y, v)
        return R(t, v)
    zero = at(D.zgt, n)
    available0 = intro_all([(j, w)], total(Z, zero, y, ly))
    unique0 = intro_all([(j, w), (v, cap), (t, cap)], many(single, (Z, zero), (y, ly), *slots0(ran([v, t], cap))))
    i, h = vv(2402, 2)
    origin = split(inst(trees, i, hyp(LT(i, w))), 5)[-1]
    matches = intro_all([(i, w), (h, cap)], many(origin, (y, ly), (h, hyp(LT(h, cap)))))
    scaled = law(expand.copy('scale_count', substitute), *frame(), w, s, *fr, unit, available0, unique0, matches)
    exists, counts, same = split(scaled, 3)
    bound = suc(mul(w, O))
    want = hyp(count(w, lambda i: hit(i, y), b))

    def use_count(la, data):
        proof = apply(many(same, (a, la), (b, hyp(LT(b, bound)))), data, want)
        return rw(proof, lambda t: AND(LT(t, big), T(Z, y, t)), pair(la, data))
    bottom = intro_all([(y, u)], pair(counts, intro_all([(b, bound)], intro(want.f, get(exists, a, use_count)))))
    result = pack(choices, all2, one2, step2, intro_all([(root, big)], intro(source0.f, top2)), bottom)
    return gens([*frame(), n, u, w, s, e], intros(hs, result))


if __name__ == '__main__':
    run(prove)
