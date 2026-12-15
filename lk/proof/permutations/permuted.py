"""Average three masked numerators. The error increases only linearly with height."""
from anchor import *
from toolsum import pos_product
import sys
from permute import Reindex, perm


def du(t):
    return t + t


def expressions(a, b, c, flip0):
    return (b + c, du(a)) if flip0 else (du(a), b + c)


def generate():
    q, r, n, A, d, e, M, c, p0, p1, p2 = vs(2100, 11)
    k, z, w, x, t = vs(2111, 5)
    i, j = vs(3805, 2)
    S.limits.update({k: None, z: None, w: None, x: r, t: q, i: None, j: None})
    names = ['tree', 'left', 'right']

    def tests(x, t):
        a, b = tagged(62, i, x, t), tagged(62, j, x, t)
        h = tagged(57, x, t)
        return [OR(AND(-h, a), AND(h, b)), a, b]
    bits = {str(v): lambda u, s, v = v: tests(u, s)[v] for v in range(3)}
    X, T, rx, rt = vs(2120, 4)
    S.limits.update({X: r, T: q})
    ux = lambda l, h: tagged(63, z, l, h)
    ut = lambda l, h: tagged(64, z, l, h)
    bits.update({'mx': ux, 'mt': ut})
    home = Actual(bits, dict.fromkeys(names, c))

    def binder(tab):
        if tab.name.endswith('in'):
            return 41
        if tab.name.endswith('out'):
            return 7
        return 9 if tab.name.split()[-1] in ('cs', 'rs', 'rect') else 8
    home.binder = binder
    values = [atom(side, 4) for side in names]
    # These three bit tables have i,j as free parameters in their graphs.
    leaves = [atom(str(v), 2) for v in range(3)]

    def sums(tag, params, weight):
        inside = Scan(tag + 'in', t, [*params, x], weight)
        outside = Scan(tag + 'out', x, params, inside())
        return inside, outside
    inside, outside = zip(*(sums(name, [k, z], obj(k, z, x, t)) for name, obj in zip(names, values)))
    cols, counts = zip(*(sums(str(v), [], a(x, t)) for v, a in enumerate(leaves)))
    N = mul(r, q)
    positive = pos_product(assume('points', LT(W.Z, r)), assume('tests', LT(W.Z, q)))
    pm = assume('nonempty', LT(W.Z, M))

    def aggregates(index, place):
        return [scan(None, {k: index, z: place}) for scan in outside]

    def data(index, place):
        return [a(index, place, x, t) for a in values]
    root = [p0, p1, p2]

    def conjunction(lst):
        a, *rest = lst
        return both(a, conjunction(rest)) if rest else a
    # Successful agreement of the two supplied indices with all three leaves.
    law = Statement([], conjunction([eq(v, num(c) * u(X, T)) for v, u in zip(data(W.Z, z), leaves)]))
    comparison = bounded_all(guards([x, t, X, T]), chain(ux(x, X), ut(t, T), law.f))
    provision = conj(perm(r, ux), perm(q, ut), comparison)
    supplied = assume('leaf indices', Ball(z, M, Bex(i, A, Bex(j, A, provision))))
    mx, mt, terms = split(hyp(provision), 3)
    raxis = Reindex('mx', x, X, rx, ux, atom('mx', 2), mx)
    taxis = Reindex('mt', t, T, rt, ut, atom('mt', 2), mt)
    # Complementary upper and lower bounds on the sum of child errors.
    def local(index):
        a, b, f = data(suc(k), z)[index], data(k, z)[index], data(k, w)[index]
        return both(le(du(a), b + f + num(twice(e))), le(b + f, du(a) + num(twice(e))))
    link = Statement(guards([x, t]), conjunction([local(y) for y in range(3)]))
    children = assume('siblings', Ball(k, n, Ball(z, M, Bex(w, M, link.f))))
    constant = given('root', [x, t], conjunction([eq(a, b) for a, b in zip(data(n, W.Z), root)]))

    def extract(rule, index, sub=None):
        def read(env):
            return split(rule.use(env, sub), 3)[index]
        return read

    def aggregate(rule, transforms):
        def ways(scans):
            return [(s, rn) for s in scans for rn in transforms]
        return integrate(integrate(rule, t, ways(inside) + list(cols)), x, ways(outside) + list(counts))

    def elementary(index):
        # The input of a tree is (x,t). On this leaf the prediction test
        # reads the corresponding (X,T). Both relations can depend on z.
        mask = hyp(ux(x, X))

        def one(env, edge):
            local = apply(many(terms, *[(v, env.bound(v, S.limits[v])) for v in (x, t, X, T)]), mask, edge)
            result = Rule(law, local).use(env)
            return split(result, 3)[index]
        f = leaves[index](X, T)
        column = Scan('new' + str(index) + 'in', T, [X], f)
        count = Scan('new' + str(index) + 'out', X, [], column())
        lhs = data(W.Z, z)[index]
        sub = taxis.prove('t' + str(index), lhs, num(c) * f, [(inside[index], {k: W.Z})], [column], one)

        def two(env, edge):
            return cut(edge, sub.use(env))
        total = raxis.prove('x' + str(index), *sub.ast[1:], [(outside[index], {k: W.Z})], [count], two)
        # Rebinding the two dummy indices gives the original comparison.
        st = Statement([], eq(aggregates(W.Z, z)[index], num(c) * counts[index]()))
        return Rule(st, total.pr)
    initials = [elementary(v) for v in range(3)]

    def last(index):
        f = eq(data(n, W.Z)[index], root[index])
        return aggregate(prove([x, t], f, extract(constant, index)), [{k: n, z: W.Z}])
    ends = [last(v) for v in range(3)]

    def inequality(reverse):
        a, b = expressions(*[num(v) for v in root], reverse)
        return le(num(d) * a, num(d) * b + num(twice(c)) + num(n) * num(d) * num(twice(twice(e))))

    def run(reverse):
        def components(xs):
            return expressions(*xs, reverse)
        l0, r0 = components([scan() for scan in counts])
        baseline = Statement([], le(num(d) * l0, num(d) * r0 + num(twice(N))))

        def costs(idx):
            return num(twice(c)) + num(idx) * num(d) * num(twice(twice(e)))

        def claim(idx):
            a, b = components(aggregates(idx, z))
            return Statement([(z, M)], le(num(d) * a, num(d) * b + num(N) * costs(idx)))

        def initialize0(env, li, lj, match):
            hypothesis = many(discrepancy, (i, li), (j, lj))
            raw = Rule(baseline, proj(hypothesis, int(reverse))).use(env)
            sub = [cut(match, rule.use(env)) for rule in initials]
            eqs = [eqop(sub[0], sub[0], add), eqop(sub[1], sub[2], add)]
            if reverse:
                eqs.reverse()
            lhs, rhs = [lift(v, lambda k: mul(d, k)) for v in eqs]
            scaled = P.scale(c, raw)
            pr = P.adjust(scaled, D.data(lhs)[1], add(D.data(rhs)[1], mul(N, twice(c))))
            moved = right(lift(flip(rhs), lambda u: add(u, mul(N, twice(c)))), left(flip(lhs), pr))
            _, l, rhs0 = claim(W.Z).ast
            return P.adjust(moved, env(l), env(rhs0))

        def step_rule():
            a, b = components(data(suc(k), z))
            f, g = components(data(k, z))
            u, v = components(data(k, w))
            test = le(du(a) + g + v, du(b) + f + u + num(twice(twice(twice(e)))))

            def derive(env):
                rs = split(Rule(link, hyp(link.f)).use(env), 3)
                aa, bb, cc = [proj(h, v) for h, v in zip(rs, [int(reverse), int(not reverse), int(not reverse)])]
                return P.adjust(P.plus(aa, aa, bb, cc), env(test[1]), env(test[2]))
            return aggregate(prove([x, t], test, derive), [{}, {k: suc(k)}, {z: w}])

        def local_reads(env, fn):
            old = len(env.hidden)
            result = fn()
            before = env.hidden[:old]
            env.hidden = env.hidden[old:]
            p = env.finish(result)
            env.hidden = before
            return p

        def start(env):
            def bind(li, lj, formula):
                return local_reads(env, lambda: initialize0(env, li, lj, formula))
            return wrap_ex(inst(supplied, z, env.bound(z, M)), [i, j], bind)
        base = claim(W.Z).prove(start)
        current = claim(k)
        next_ = claim(suc(k))
        target = IF(LT(k, suc(n)), current.f)
        Lk = hyp(LT(suc(k), suc(n)))
        uk = use(at(D.pred, k, n), Lk)
        prev = Rule(current, use(hyp(target), lt_trans(uk, at(D.gt, n))))
        total = step_rule()

        def step(env):
            here = many(children, (k, uk), (z, env.bound(z, M)))

            def average(lw, rule):
                env.bound(w, M, lw)
                past = plus_bounds(prev.use(env), prev.use(env, {z: w}))
                summed = P.scale(d, cut(rule, total.use(env)))
                lhs0, rhs0 = env(next_.ast[1]), env(next_.ast[2])
                p, q0, u, v = [a for seed in [z, w] for a in components(aggregates(k, seed))]
                common = env(num(d) * (p + q0 + u + v))
                twice_bound = P.cancel(plus_bounds(summed, past), twice(lhs0), twice(rhs0), common)
                negative = hyp(LT(rhs0, lhs0))
                return prove_by_contra(negative.f, twice_lt(negative), twice_bound)
            return get(here, w, lambda lw, rule: local_reads(env, lambda: average(lw, rule)))
        advance = next_.prove(step).pr
        source = intro(LT(W.Z, suc(n)), base.pr)
        out = induction(k, target, source, intro(Lk.f, advance))
        final = Rule(claim(n), use(at(out, n), at(D.gt, n)))
        bound = inequality(reverse)

        def finish(env):
            env.bound(W.Z, M, pm)
            tree = final.use(env, {z: W.Z})
            sub = [end.use(env) for end in ends]
            eqs = [eqop(sub[0], sub[0], add), eqop(sub[1], sub[2], add)]
            if reverse:
                eqs.reverse()
            lhs, rhs = [lift(v, lambda k: mul(d, k)) for v in eqs]
            shifted = right(lift(rhs, lambda u: add(u, env(num(N) * costs(n)))), left(lhs, tree))
            return cancel_times(positive, P.adjust(shifted, mul(N, env(bound[1])), mul(N, env(bound[2]))))
        return prove([], bound, finish).pr

    def premise(reverse):
        l, r = expressions(*[scan() for scan in counts], reverse)
        return Statement([], le(num(d) * l, num(d) * r + num(twice(N)))).f
    discrepancy = assume('hybrid', Ball(i, A, Ball(j, A, AND(premise(False), premise(True)))))
    out = pair(run(False), run(True))
    return close([q, r, n, A, d, e, M, c, *root], out)


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(generate())
