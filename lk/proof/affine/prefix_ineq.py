"""Exact counting on labels for one output point. Add the fresh hits and remove overlaps."""
from tree_blocks import *
import counts as CT
from fibers import count


def hit(c, x):
    return literal(200, [c, x], W.Z)


def image(x):
    return literal(201, [x], W.Z)


def independent(c, j):
    return lambda x: literal(202, [c, j, x], W.Z)


def joint(c, j):
    return lambda x: AND(hit(c, x), hit(j, x))


def prefix(q, c):
    r = V(1590)
    return lambda x: AND(IF(EQ(c, q), image(x)), IF(-EQ(c, q), Bex(r, c, hit(r, x))))


def filtered(c, j):
    r = V(1590)
    return lambda x: AND(hit(c, x), Ball(r, j, -hit(r, x)))


def covered(K, q):
    t, x = vv(1591, 2)
    return every([(t, q), (x, K)], [hit(t, x)], image(x))


def joint_bound(K, q):
    c, j, w, i = vv(1593, 4)
    b = CT.bound(K)
    return every([(c, q), (j, c), (w, b), (i, b)], [count(K, joint(c, j), w), count(K, independent(c, j), i)], LE(w, mul(q, i)))


def prove():
    Z, O = W.Z, W.O
    K, q, c, j, x, h, u, v, w, i, p, s, r = vv(1600, 13)
    b = CT.bound(K)
    eq, adj, derive = setup_normal()
    holds = hyp(covered(K, q))
    bound = hyp(joint_bound(K, q))
    lc, lj, lx = hyp(LT(c, q)), hyp(LT(j, c)), hyp(LT(x, K))

    def put(c, le, p):
        seen = Bex(V(1590), c, hit(V(1590), x))

        def send(lr, info):
            return use(many(holds, (r, lt_le(lr, le)), (x, lx)), info)
        return pair(intro(EQ(c, q), get(p, r, send)), intro(-EQ(c, q), p))

    def col(f):
        return CT.Count(K, f)
    h0 = filtered(c, Z)
    top = prefix(q, q)
    test = proj(hyp(h0(x)), 0)
    img = use(many(holds, (c, lc), (x, lx)), test)
    strong = pair(intro(EQ(q, q), img), intro(-EQ(q, q), absurd(refl(q), hyp(-EQ(q, q)), Bex(V(1590), q, hit(V(1590), x)))))
    rule = intro_all([(x, K)], intro(h0(x), strong))
    sm = CT.sum_bound(K, [col(h0), col(top)], rule)
    first = intro_all([(c, q)], sm)
    print('top', W.proofs, flush=True)
    old, new, both0 = filtered(c, j), filtered(c, suc(j)), joint(c, j)
    a0, d0 = split(hyp(old(x)))
    yes = pair(a0, hyp(hit(j, x)))
    lr = hyp(LT(r, suc(j)))
    miss = hyp(-hit(j, x))
    last = rw(flip(hyp(EQ(r, j))), lambda i: -hit(i, x), miss)
    no = cases(use(at(D.last, r, j), lr), inst(d0, r, hyp(LT(r, j))), last)
    exclude = gen(V(1590), at(gen(r, intro(lr.f, no)), V(1590)))
    val = OR(new(x), both0(x))

    def inject(p, side):
        left, right = W.expr[val][1:]
        return W.Fact(val, p.ctx, W.line('or', W.line('w', p.n, right if side == 0 else left), left, right))
    choice = by_cases(hit(j, x), lambda p: inject(yes, 1), lambda p: inject(pair(a0, exclude), 0))
    cover = intro_all([(x, K)], intro(old(x), choice))
    cs = [col(old), col(new), col(both0)]
    sub = CT.sum_bound(K, cs, cover)
    bs = [(a, hyp(LT(a, b))) for a in [v, w, i]]
    test1 = cs[0].val(K, v)
    test2 = cs[1].val(K, w)
    test3 = count(K, independent(c, j), i)

    def via(lu, record):
        small = apply(many(sub, *bs[:2], (u, lu)), hyp(test1), hyp(test2), record)
        big = apply(many(bound, (c, lc), (j, lj), (u, lu), bs[2]), record, hyp(test3))
        return derive(v, add(w, mul(q, i)), small, big)
    second = intro_all([(c, q), (j, c), (v, b), (w, b), (i, b)], intros([test1, test2, test3], get(at(cs[2].exists, K), u, via)))
    print('filter', W.proofs, flush=True)
    cur, fresh, grown = prefix(q, c), filtered(c, c), prefix(q, suc(c))
    ne = prove_by_contra(EQ(c, q), L(hyp(EQ(c, q)), lc), pa(15, q))
    seen = use(proj(hyp(cur(x)), 1), ne)
    cutoff = D.discard(c, q, lc)

    def witness(lr, part):
        return give(Bex(V(1590), suc(c), hit(V(1590), x)), r, lt_trans(lr, at(D.gt, c)), part)
    old0 = put(suc(c), cutoff, get(seen, r, witness))
    new0 = put(suc(c), cutoff, witness0(c, x, proj(hyp(fresh(x)), 0)))

    def contradiction(lr, part):
        return absurd(part, inst(proj(hyp(fresh(x)), 1), r, lr), LT(Z, Z))
    notboth = prove_by_contra(fresh(x), get(seen, r, contradiction), pa(15, Z))
    src = [col(cur), col(fresh), col(grown)]
    out = [u, v, w]
    prev = vv(1615, 3)

    def ids(x):
        return [s.val(x, i) for s, i in zip(src, out)]
    bounds = [(i, b) for i in out]

    def inv(x):
        return IF(LE(x, K), every(bounds, ids(x), LE(add(u, v), w)))

    def wrap(x, p):
        return intro(LE(x, K), intro_all(bounds, intros(ids(x), p)))
    init = wrap(Z, derive(add(u, v), w, same_le(src[0].initial(u)), same_le(src[1].initial(v)), pa(5, w)))
    more = hyp(LE(suc(x), K))
    old1 = use(hyp(inv(x)), weak_lt(lx))

    def run(ps):
        if len(ps) < 3:
            n = len(ps)
            return get(at(src[n].exists, x), prev[n], lambda lp, hp: run(ps + [(lp, hp)]))
        prior = apply(many(old1, *[(i, y[0]) for i, y in zip(prev, ps)]), *[y[1] for y in ps])

        def update(a, d, e):
            values = [t.step(x, lx, u, p, pr[0], flag) for t, u, p, pr, flag in zip(src, out, prev, ps, [a, d, e])]
            slack = [pa(5, O)] if a.f == -cur(x) and d.f == -fresh(x) and e.f == grown(x) else []
            return derive(add(u, v), w, prior, same_le(values[0]), same_le(values[1]), same_le(flip(values[2])), *slack)

        def nothing(a, d):
            return by_cases(grown(x), lambda e: update(a, d, e), lambda e: update(a, d, e))

        def other(a):
            return by_cases(fresh(x), lambda d: update(a, d, new0), lambda d: nothing(a, d))
        pr = by_cases(cur(x), lambda a: update(a, notboth, old0), other)
        for _, hit0 in ps:
            pr = cut(hit0, pr)
        return pr
    step = wrap(suc(x), cut(lt_le(at(D.gt, x), more), run([])))
    total = use(at(induction(x, inv(x), init, step), K), pa(15, K))
    third = intro_all([(c, q)], total)
    return gens([*AC.frm, K, q], intros([*CT.guards, LE(K, CT.high), holds.f, bound.f], pack(first, second, third)))


def witness0(c, x, flag):
    return give(Bex(V(1590), suc(c), hit(V(1590), x)), c, at(D.gt, c), flag)


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
