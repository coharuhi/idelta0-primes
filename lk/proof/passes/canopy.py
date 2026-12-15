"""From the uniform first row theorem to the unmasked indexed tree for pass two."""
from sibling import *
from common import cancel_times
import polynomial as P


def costbound(e):
    return LE(add(twice(F.c), mul(mul(F.wide, F.d), twice(twice(W.O)))), mul(F.d, twice(e)))


def prove():
    joined = load_goal('joined')
    pre, whole = open0(at(joined, *constants()), 39)
    n, u, c = rows(F.J), F.coarse[2], F.c
    E = V(3180)
    positive = hyp(LT(W.Z, F.d))
    budget = hyp(costbound(E))
    each, changes = split(apply(at(reuse.copy('sibling'), *constants()), *map(hyp, guards0(pre))))
    meter = reuse.copy('seedrate')
    pinned = reuse.copy('pin')
    Z, O = W.Z, W.O
    k, z, w, d, v, t, s, x, p = vv(3181, 9)
    ctx = F.context
    context = [hyp(LT(q, u)) for q in ctx]
    lk, lz, lw, ld = hyp(LT(k, n)), hyp(LT(z, u)), hyp(LT(w, u)), hyp(LT(d, u))

    def tree(lcode, data):
        *frame, forall = split(data, 9)
        common = [*map(hyp, pre[:5]), hyp(pre[6]), proj(frame[4], 0)]
        endpt = split(frame[7], 3)[2]
        prefix = [*constants(), F.code]

        def readings(k, z):
            return split(apply(at(meter, *prefix, k, z, *ctx), *common), 4)
        rate_template = readings(k, z)[0].f

        def rate(k0, z0, v0):
            return position0(cut_bex(rate_template), [k, z, W.expr[rate_template][1]], [k0, z0, v0])

        def valid(k, z, v):
            top = EQ(k, n)
            return AND(IF(top, rate(k, Z, v)), IF(-top, rate(k, z, v)))

        def value(pr, test):
            return use(proj(pr, int(test.f < 0)), test)

        def select(test):
            y = Z if test.f > 0 else z

            def got(lv, r):
                def out(flag, case):
                    return intro(flag, r if test.f == flag else absurd(test, hyp(flag), case))
                a = EQ(k, n)
                return give(Bex(v, suc(c), valid(k, z, v)), v, lv, pair(out(a, rate(k, Z, v)), out(-a, rate(k, z, v))))
            return get(readings(k, y)[0], v, got)
        total = gens([k, z], intros([LE(k, n), lz.f], by_cases(EQ(k, n), select, select)))

        def unique0(k, z, v, t, l, r):
            return apply(at(readings(k, z)[1], v, t), l, r)

        def unique1(test):
            a, b = [value(hyp(valid(k, z, f)), test) for f in (v, t)]
            return unique0(k, Z if test.f > 0 else z, v, t, a, b)
        single = gens([k, z, v, t], intros([LE(k, n), valid(k, z, v), valid(k, z, t)], by_cases(EQ(k, n), unique1, unique1)))
        leaf0 = value(hyp(valid(Z, z, v)), neq(hyp(pre[35])))
        a, b = split(apply(at(pinned, *prefix, z, *ctx), *common))
        leaf = intro_all([(z, u)], gen(v, intro(valid(Z, z, v), pair(
            intro(pin(z), use(at(use(a, hyp(pin(z))), v), leaf0)),
            intro(-pin(z), use(at(use(b, hyp(-pin(z))), v), leaf0))))))

        def fixed(lp, g):
            actual = value(hyp(valid(n, z, t)), refl(n))
            eq = unique0(n, Z, t, p, actual, g)
            target = intro_all([(z, u)], gen(t, intro(valid(n, z, t), eq)))
            return give(Bex(p, suc(c), target.f), p, lp, target)
        root = get(readings(n, Z)[0], p, fixed)
        placed = hyp(slot(k, d))
        flip0 = hyp(change(u, d, z, w))
        first = value(hyp(valid(k, z, v)), neq(lk))
        second = value(hyp(valid(k, w, t)), neq(lk))

        def parent(test):
            last = test.f > 0
            y, ly = (Z, proj(hyp(pre[17]), 0)) if last else (z, lz)
            parent0 = value(hyp(valid(suc(k), z, s)), test)
            choice = or2(EQ(z, y), test) if last else or1(refl(z), EQ(suc(k), n))
            options = apply(at(changes, k, d, z, w, y), lk, ld, placed, flip0, choice)
            rule = many(forall, (k, lk), (y, ly), *zip(ctx, context))

            def pair0(rev):
                a, b = (w, z) if rev else (z, w)
                g = hyp(W.expr[options.f][1 + int(rev)])
                branch = apply(at(rule, a, b), *split(g))

                def compare(lp, lq, lr, stats):
                    *rs, estimate = split(stats, 4)

                    def same(i, j, h0, out, info):
                        raw = apply(at(readings(j, h0)[2], F.code, F.wide, F.tl[i]), endpt, rs[i])
                        return unique0(j, h0, F.tl[i], out, raw, info)
                    eq = same(0, suc(k), y, s, parent0)
                    eq1 = same(1, k, a, t if rev else v, second if rev else first)
                    eq2 = same(2, k, b, v if rev else t, first if rev else second)
                    es = P.both(eq, eq, add)
                    eb = P.both(eq1, eq2, add)
                    if rev:
                        eb = trans(eb, pa(3, t, v))

                    def side(p, e0, e1):
                        l, x = D.data(e0)
                        r, y = D.data(e1)
                        D0 = F.d
                        q = right(pa(2, mul(D0, r), twice(c), mul(mul(F.wide, D0), twice(twice(O)))), p)
                        q = le_le(q, D.plus_l(mul(D0, r), budget))
                        q = right(flip(pa(14, D0, r, twice(E))), q)
                        res = cancel_times(positive, q)
                        return right(lift(e1, lambda h: add(h, twice(E))), left(e0, res))
                    return pair(side(proj(estimate, 0), es, eb), side(proj(estimate, 1), eb, es))
                return wrap_ex(branch, F.tl, compare)
            return cases(options, pair0(False), pair0(True))
        combined = by_cases(EQ(suc(k), n), parent, parent)
        tests = [lk.f, ld.f, placed.f, lz.f, lw.f, flip0.f, valid(k, z, v), valid(k, w, t), valid(suc(k), z, s)]
        step = gens([k, d, z, w, v, t, s], intros(tests, combined))
        laws = intro_all(list(zip(ctx, [u] * len(ctx))), pack(total, single, leaf, root, step))
        return give(Bex(F.code, mul(F.treebase[1], F.treebase[2]), laws.f), F.code, lcode, laws)
    result = pack(hyp(pre[17]), each, get(whole, F.code, tree))
    return gen(E, intro(joined.f, gens(constants(), intros([*pre, positive.f, budget.f], result))))


if __name__ == '__main__':
    setup0(sys.argv[1])
    W.finish(prove())
