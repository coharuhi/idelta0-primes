"""Use the first-pass approximation for all three tests with a common second-pass mask."""
from canopy import *
from xormask import graph
from trio import apply0, bind, num
import span


def salt(i, X, T):
    def join(a, b):
        return add(mul(add(a, b), add(a, b)), a)
    return R(join(i, join(X, T)), suc(V(3202)))


def masked(n, z, X, T, x):
    return graph(n, lambda k: salt(k, X, T), z, x)


def for_mask(name):
    x, t = vv(2395, 2)

    def replace(a, b):
        return salt(a, x, t) if b == W.Z else R(a, b)
    return gens([x, t], expand.copy(name, replace))


def twist(n, c, L0, B, dn, each, proof, bound, moveflip, how):
    Z, O = W.Z, W.O
    k, z, X, t = vv(1550, 4)
    v = V(1560)
    a, s = vv(1570, 2)
    d, y, x, j, g, w, p = vv(2370, 7)
    total, unique, leaf, root0, sibling = split(proof, 5)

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
    permute = moveflip
    take, one = split(proj(use(at(how, X, t, n), dn), 0))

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
            b = move(flip(eq), lambda p: valid(k, p, s), proj(g2, 1))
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
            return move(eq, lambda u: valid(k, u, v), proj(data, 1))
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
    place = hyp(slot(k, d))
    flip0 = hyp(change(n, d, z, y))
    val0 = hyp(get0(k, z, X, t, v))
    val1 = hyp(get0(k, y, X, t, a))
    val2 = hyp(get0(suc(k), z, X, t, s))

    def pair0(lx, g1, lw, g2):
        hit, old = split(g1)
        other, new = split(g2)
        together = apply(at(permute, X, t, n, d, z, y, x, w), flip0, hit, other)
        parent = pick(suc(k), z, D.discard(k, L0, lk), lz, x, lx, s, val2, hit)
        return apply(at(sibling, k, d, x, w, v, a, s), lk, ld, place, lx, lw, together, old, new, parent)
    raw0 = choose0(k, z, X, t, v, val0, pair(weak_lt(lk), lz))
    raw1 = choose0(k, y, X, t, a, val1, pair(weak_lt(lk), ly))
    local = get(raw0, x, lambda l, f: get(raw1, w, lambda ll, ff: pair0(l, f, ll, ff)))
    law = gens([k, d, z, y, X, t, v, a, s], intros([lk.f, ld.f, place.f, lz.f, ly.f, flip0.f, val0.f, val1.f, val2.f], local))
    return [dn, each, all_, upper, single, leaves, root, law]


def three(n, c, L0, B, Q, rho, parts0):
    Z = W.Z
    dn, each = parts0[0][:2]
    base = [pr for group in parts0 for pr in group[2:5]]

    def val(i, k, z, X, t, v):
        f = at(parts0[i][2], k, z, X, t).f
        return W.sub(cut_bex(f), W.expr[f][1], v)
    k, z, y, X, t = vv(2111, 5)
    x, d = vv(2316, 2)
    lk, lz, lx, ly = [hyp(LT(a, b)) for a, b in [(k, L0), (z, n), (x, n), (y, n)]]
    point = hyp(masked(n, z, X, t, x))

    def leaf(i):
        v = V(2600 + 2 * i)
        hit = hyp(val(i, Z, z, X, t, v))
        raw = apply(at(parts0[i][5], z, X, t, x, v), lz, lx, point, hit)
        return intro_all([(v, B)], intro(hit.f, raw))
    leaves = gens([z, X, t, x], intros([lz.f, lx.f, point.f], apply0([leaf(i) for i in range(3)])))

    def flipmask(a, b):
        return EQ(a, d) if b == W.Z else R(a, b)
    perm = proj(proj(use(at(expand.copy('xormask', flipmask), n), dn), 0), 0)

    def step(ld, slot):
        def flip0(ly, changed):
            assumptions = []
            done = []
            for i in range(3):
                w, v, a = vv(2600 + 3 * i, 3)
                current = []
                for l, f, g in [(w, suc(k), z), (v, k, z), (a, k, y)]:
                    pr = hyp(val(i, f, g, X, t, l))
                    assumptions.append(((l, B), pr))
                    current.append(pr)
                local = at(parts0[i][7], k, d, z, y, X, t, v, a, w)
                done.append(apply(local, lk, ld, proj(slot, 1), lz, ly, changed, current[1], current[2], current[0]))
            common = intro_all([(X, rho), (t, Q)], bind(assumptions, apply0(done)))
            return give(Bex(y, n, common.f), y, ly, common)
        return get(inst(perm, z, lz), y, flip0)
    sibling = intro_all([(k, L0), (z, n)], get(inst(each, k, lk), d, step))

    def root(index, pr):
        if index < 3:
            label = V(2108 + index)

            def got(lp, data):
                conclusion = root(index + 1, [*pr, (label, data)])
                return give(Bex(label, suc(c), conclusion.f), label, lp, conclusion)
            return get(parts0[index][6], label, got)
        assumptions = []
        values = []
        characterize = []
        for i, (p, data) in enumerate(pr):
            v = V(2600 + i)
            flag = hyp(val(i, L0, Z, X, t, v))
            assumptions.append(((v, B), flag))
            values.append(apply(at(proj(data, 1), Z, X, t, v), proj(dn, 0), flag))
            characterize.append(proj(data, 0))
        constant = intro_all([(X, rho), (t, Q)], bind(assumptions, apply0(values)))
        return pack(*characterize, constant)
    result = pack(*base, proj(dn, 0), leaves, sibling, root(0, []))
    return result


def context3():
    return [vv(3190 + 4 * i, 4) for i in range(3)]


def prove():
    E = V(3180)
    raw = at(reuse.copy('canopy'), E)
    joined = load_goal('joined')
    pre, res = open0(at(use(raw, joined), *constants()), 41)
    dn, each, family = split(res, 3)
    u = F.coarse[2]
    n = rows(F.J)
    c = F.c
    q = F.q
    B = suc(span.up(q, 8))
    power = proj(hyp(pre[5]), 0)
    for _ in range(7):
        power = span.pos2(power)
    limits = D.factor(power, span.up(q, 7))
    bound = D.bounded_succ(le_le(hyp(pre[9]), limits))
    swap = for_mask('commute')
    how = for_mask('xormask')

    def make(lcode, record):
        allargs = context3()
        parts0 = []
        for ctx in allargs:
            entry = many(record, *[(a, hyp(LT(a, u))) for a in ctx])
            parts0.append(twist(u, c, n, B, dn, each, entry, bound, swap, how))
        result = three(u, c, n, B, q, F.R0, parts0)
        tree = gen(V(3202), intro_all([(v, u) for ctx in allargs for v in ctx], result))
        return give(Bex(F.code, mul(F.treebase[1], F.treebase[2]), tree.f), F.code, lcode, tree)
    return gen(E, intro(joined.f, gens(constants(), intros(pre, get(family, F.code, make)))))


if __name__ == '__main__':
    setup0(sys.argv[1])
    W.finish(prove())
