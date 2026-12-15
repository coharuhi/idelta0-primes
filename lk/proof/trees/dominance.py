"""Install the genuine common-edge graph in the comparison lemma and compare two events."""
from synchronized_tree import *
import synchronized_tree as CT


def boot0(path):
    start0(path)
    global n, u, c, pre, ext, code, zero, slack
    n, u, c, pre, ext, code, zero, slack = CT.n, CT.u, CT.c, CT.pre, CT.ext, CT.code, CT.zero, CT.slack


def fetch(group, ctx):
    return split(many(group, *[(x, hyp(LT(x, u))) for x in ctx]), 5)


def shape(clauses):
    k, z, v = vv(2956, 3)
    raw = many(clauses[0], (k, hyp(LT(k, suc(n)))), (z, hyp(LT(z, u)))).f
    return W.sub(cut_bex(raw), W.expr[raw][1], v)


def maps(signals):
    graph = [shape(clauses) for clauses in signals]

    @cache
    def insert(q, v):
        try:
            op, args = parts(q)
        except (ValueError, AssertionError, IndexError):
            return R(q, v)
        if op == 22 and len(args) == 4 and v == zero:
            return edge(*args)
        if op in [23, 24] and len(args) == 2:
            return position0(graph[op - 23], vv(2956, 3), [*args, v])
        return R(q, v)
    return insert


def compare(branches, signals):
    one = W.O
    k, z, l, w, a, b, d, v, s, t = vv(3302, 10)
    lz = hyp(LT(z, u))
    mapper = maps(signals)
    base = at(expand.copy('linearorder', mapper), n, u, suc(c), suc(c), slack, slack, one, one, zero)
    rules = [branches, *signals[0][:2], *signals[1][:2]]
    needed, estimate = open0(base, 6)
    for h, f in zip(rules, needed):
        difference(h.f, f)
        estimate = cut(h, estimate)
    left0, right0 = signals[0][3], signals[1][3]

    def evaluations(src, p):
        law = at(inst(src, z, lz), p)
        return hyp(arg(law.f)), split(use(law, hyp(arg(law.f))))
    A0, (atop, abot) = evaluations(left0, a)
    B0, (btop, bbot) = evaluations(right0, v)
    test0, test1 = arg(atop.f), arg(btop.f)
    included = hyp(Ball(z, u, IF(test0, test1)))

    def yes(f):
        p = use(atop, f)
        q = use(btop, use(inst(included, z, lz), f))
        return same_le(trans(p, flip(q)))

    def no(f):
        return left(flip(use(abot, f)), pa(5, v))
    raw = by_cases(test0, yes, no)
    scaled = P.adjust(raw, mul(one, a), add(mul(one, v), zero))
    initial = intro_all([(z, u), (a, suc(c)), (v, suc(c))], intros([A0.f, B0.f], scaled))
    difference(needed[-1], initial.f)
    estimate = cut(initial, estimate)
    p, q = vv(3350, 2)

    def finish(p0, q0):
        result = use(at(estimate, n), pa(15, n))
        positive = proj(hyp(pre[17]), 0)
        lhs, rhs = open0(many(result, (zero, positive), (p, p0), (q, q0)), 2)
        return lhs, P.adjust(rhs, p, add(q, mul(n, twice(slack))))
    lp, lq = hyp(LT(p, suc(c))), hyp(LT(q, suc(c)))
    conditions, final = finish(lp, lq)
    return intro(included.f, intro_all([(p, suc(c)), (q, suc(c))], intros(conditions, final)))


def prove():
    source = at(reuse.copy('synchronized_tree'), *ext)
    hs, whole = open0(source, 54)
    supplied, trees = split(whole)

    def make(lcode, group):
        a, b, d, e = vv(3344, 4)
        one = fetch(group, [a, b])
        other = fetch(group, [d, e])
        conclusion = compare(supplied, [one, other])
        dominance = intro_all([(i, u) for i in [a, b, d, e]], conclusion)
        result = pair(group, dominance)
        bound = W.expr[first0(W.expr[trees.f][2])][2]
        return give(Bex(code, bound, result.f), code, lcode, result)
    return gens(ext, intros(hs, pair(supplied, get(trees, code, make))))


if __name__ == '__main__':
    boot0(sys.argv[1])
    W.finish(prove())
