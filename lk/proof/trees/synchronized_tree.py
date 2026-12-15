"""Supply the common cube edges, leaves and normalized error for the full-length pass."""
from widechildren import *
from common import cancel_times
import polynomial as P
import linearorder as LO


def start0(path):
    declare(path)
    global n, u, c, d0, slack, pre, ext, physical, code, zero
    n, u, c, d0 = S.n, M2.u, S.c, S.arith[-1]
    slack = add(d0, twice(mul(S.width, B1.e)))
    pre = M2.gs
    ext = B1.allargs
    physical = S.physical
    code = F.code
    zero = W.Z


def edge(k, z, l, w):
    i = V(3330)
    return AND(EQ(l, z), Bex(i, u, AND(slot(k, i), change(u, i, z, w))))


def fee(s):
    h, t, e = vv(3340, 3)
    lhs = add(twice(mul(h, h)), mul(mul(t, h), twice(twice(e))))
    rhs = mul(h, twice(add(h, twice(mul(t, e)))))
    raw = at(gens([h, t, e], P.identity_eq(lhs, rhs)), d0, S.width, B1.e)
    return rw(flip(s), lambda a: EQ(add(twice(a), mul(mul(S.width, d0), twice(twice(B1.e)))), mul(d0, twice(slack))), raw)


def prove():
    host = load_goal('registered')
    joint = load_goal('doublepass')
    linked = use(at(host, *ext), joint)
    family = apply(linked, *map(hyp, pre))
    enough = hyp(EQ(c, mul(d0, d0)))
    bill = fee(enough)
    pay = hyp(pre[39])
    total, change0 = split(apply(at(reuse.copy('widechildren'), *ext), *map(hyp, guards0(pre))))
    x0, b0 = vv(3331, 2)
    contexts = [(x0, hyp(LT(x0, u))), (b0, hyp(LT(b0, u)))]
    k, z, l, w, a, b, t = vv(3302, 7)
    v, p, j = vv(3333, 3)
    lk, lz, ll, lw, lj = map(hyp, [LT(k, n), LT(z, u), LT(l, u), LT(w, u), LT(j, u)])
    possible = proj(proj(use(at(expand.copy('xormask', lambda a, b: EQ(a, j) if b == zero else R(a, b)), u), hyp(pre[17])), 0), 0)

    def have(lj, data):
        def new(lw, flip0):
            left = EQ(z, z)
            tr = rest0(edge(k, z, z, w))
            rule = pair(refl(z), give(tr, j, lj, pair(proj(data, 1), flip0)))
            goal = Bex(l, u, Bex(w, u, edge(k, z, l, w)))
            return intro_exists(goal, [(z, lz), (w, lw)], rule)
        return get(inst(possible, z, lz), w, new)
    available = intro_all([(k, n), (z, u)], get(inst(total, k, lk), j, have))

    def make(lcode, data):
        rates, step = split(data)

        def laws(k, z):
            return split(at(rates, k, z, x0, b0), 3)
        sample = laws(k, z)[0].f

        def raw(k1, z1, v1):
            return position0(cut_bex(sample), [k, z, W.expr[sample][1]], [k1, z1, v1])

        def graph(k, z, v):
            top = EQ(k, n)
            return AND(IF(top, raw(k, zero, v)), IF(-top, raw(k, z, v)))

        def value(pr, test):
            return use(proj(pr, int(test.f < 0)), test)

        def choose(test):
            y = zero if test.f > 0 else z

            def got(la, raw0):
                def out(flag, case):
                    return intro(flag, raw0 if test.f == flag else absurd(test, hyp(flag), case))
                g = EQ(k, n)
                return give(Bex(a, suc(c), graph(k, z, a)), a, la, pair(out(g, raw(k, zero, a)), out(-g, raw(k, z, a))))
            return get(laws(k, y)[0], a, got)
        all_ = intro_all([(k, suc(n)), (z, u)], by_cases(EQ(k, n), choose, choose))

        def unique(k, z, a, b, r1, r2):
            return apply(at(laws(k, z)[1], a, b), r1, r2)

        def same(test):
            av, bv = [value(hyp(graph(k, z, h)), test) for h in (a, b)]
            return unique(k, zero if test.f > 0 else z, a, b, av, bv)
        single = gens([k, z, a, b], intros([graph(k, z, a), graph(k, z, b)], by_cases(EQ(k, n), same, same)))
        leaf0 = value(hyp(graph(zero, z, a)), neq(hyp(pre[43])))
        yes, no = split(laws(zero, z)[2])

        def read(test):
            return intro(arg(test.f), use(at(use(test, hyp(arg(test.f))), a), leaf0))
        leaf = intro_all([(z, u)], gen(a, intro(graph(zero, z, a), pair(read(yes), read(no)))))

        def fixed(lp, g):
            actual = value(hyp(graph(n, z, a)), refl(n))
            eq = unique(n, zero, a, p, actual, g)
            target = intro_all([(z, u)], gen(a, intro(graph(n, z, a), eq)))
            return give(Bex(p, suc(c), target.f), p, lp, target)
        root = get(laws(n, zero)[0], p, fixed)
        same_left, step0 = split(hyp(edge(k, z, l, w)))
        first = move(same_left, lambda y: raw(k, y, b), value(hyp(graph(k, l, b)), neq(lk)))
        second = value(hyp(graph(k, w, t)), neq(lk))

        def atslot(lj, data):
            placed, flip0 = split(data)

            def parent(test):
                last = test.f > 0
                y, ly = (zero, proj(hyp(pre[17]), 0)) if last else (z, lz)
                parent0 = value(hyp(graph(suc(k), z, a)), test)
                choice = or2(EQ(z, y), test) if last else or1(refl(z), EQ(suc(k), n))
                options = apply(at(change0, k, j, z, w, y), lk, lj, placed, flip0, choice)

                def pair0(rev):
                    v0, v1 = (w, z) if rev else (z, w)
                    edge0 = [(w, lw), (z, lz)] if rev else [(z, lz), (w, lw)]
                    rule = many(step, (k, lk), (y, ly), *contexts, *edge0)
                    turn = hyp(W.expr[options.f][1 + int(rev)])
                    branch = apply(rule, *split(turn))

                    def compare(lp, lq, lr, stats):
                        *rs, estimate = split(stats, 4)
                        eq = unique(suc(k), y, F.tl[0], a, rs[0], parent0)
                        eq1 = unique(k, v0, F.tl[1], t if rev else b, rs[1], second if rev else first)
                        eq2 = unique(k, v1, F.tl[2], b if rev else t, rs[2], first if rev else second)
                        es = P.both(eq, eq, add)
                        eb = P.both(eq1, eq2, add)
                        if rev:
                            eb = trans(eb, pa(3, t, b))

                        def side(p, e0, e1):
                            old, now = D.data(e1)
                            q = right(pa(2, mul(d0, old), twice(c), mul(mul(S.width, d0), twice(twice(B1.e)))), p)
                            q = right(lift(bill, lambda i: add(mul(d0, old), i)), q)
                            q = right(flip(pa(14, d0, old, twice(slack))), q)
                            res = cancel_times(pay, q)
                            return right(lift(e1, lambda h: add(h, twice(slack))), left(e0, res))
                        return pair(side(proj(estimate, 0), es, eb), side(proj(estimate, 1), eb, es))
                    return wrap_ex(branch, F.tl, compare)
                return cases(options, pair0(False), pair0(True))
            return by_cases(EQ(suc(k), n), parent, parent)
        combined = get(step0, j, atslot)
        tests = [edge(k, z, l, w), graph(suc(k), z, a), graph(k, l, b), graph(k, w, t)]
        bounds = [(k, n), (z, u), (l, u), (w, u), (a, suc(c)), (b, suc(c)), (t, suc(c))]
        law = intro_all(bounds, intros(tests, combined))
        result = intro_all([(x0, u), (b0, u)], pack(all_, law, single, leaf, root))
        bound = W.expr[first0(W.expr[family.f][2])][2]
        return give(Bex(code, bound, result.f), code, lcode, result)
    conclusion = pair(available, get(family, code, make))
    return gens(ext, intros([host.f, joint.f, *pre, enough.f], conclusion))


if __name__ == '__main__':
    start0(sys.argv[1])
    W.finish(prove())
