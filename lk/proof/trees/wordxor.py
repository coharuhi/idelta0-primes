"""Preservation of an unordered pair of memberships suffices for the root inequality."""
from dominance import *
import dominance as Base
from xormask import graph
from pairednodes import locate


def configure0(path):
    boot0(path)
    global n, u, c, pre, ext, code, zero, slack
    n, u, c, pre, ext, code, zero, slack = Base.n, Base.u, Base.c, Base.pre, Base.ext, Base.code, Base.zero, Base.slack


def xor_rule(supplied, signals, mask):
    templates = [shape(g) for g in signals]

    @cache
    def insert(q, v):
        op, args = locate(q)
        if op == 4 and len(args) == 1:
            return slot(args[0], v)
        if op in [23, 24] and len(args) == 2:
            return position0(templates[op - 23], vv(2956, 3), [*args, v])
        if v == zero:
            return bit(q, mask)
        return R(q, v)
    p, q = vv(3380, 2)
    root = at(expand.copy('xorcompare', insert), n, u, suc(c), slack, p, q, zero)
    rules = [hyp(pre[17]), supplied, *signals[0][:2], *signals[1][:2]]
    for pr in rules:
        difference(arg(root.f), pr.f)
        root = use(root, pr)
    y, a = V(3303), V(3306)
    x, h, g, x0, h0, g0 = vv(3365, 6)
    sh = graph(u, lambda i: bit(i, mask), y, x)
    bounds = [(y, u), (x, u), *[(w, suc(c)) for w in [h, g, h0, g0]]]

    def get0(i, z, v):
        row = at(inst(signals[i][3], z, hyp(LT(z, u))), v)
        guard = hyp(arg(row.f))
        yes, no = split(use(row, guard))
        return guard, arg(yes.f), yes, no
    tests = [get0(i, z, v) for i, z, v in [(0, y, h), (0, x, g), (1, y, h0), (1, x, g0)]]
    gl, fl, fr, gr = [b[1] for b in tests]
    direct = AND(iff(gl, fr), iff(fl, gr))
    rev = AND(iff(gl, gr), iff(fl, fr))
    perm = hyp(LO.every([(y, u), (x, u)], [sh], OR(direct, rev)))

    def match(i, j, rel):
        _, flag, yes, no = tests[i]
        _, other, yes1, no1 = tests[j]

        def good(p):
            return trans(use(yes, p), flip(use(yes1, use(proj(rel, 0), p))))

        def bad(p):
            no2 = prove_by_contra(other, use(proj(rel, 1), hyp(other)), p)
            return trans(use(no, p), flip(use(no1, no2)))
        return by_cases(flag, good, bad)

    def answer(reverse):
        A, B = split(hyp(rev if reverse else direct))
        eq = P.both(match(0, 3 if reverse else 2, A), match(1, 2 if reverse else 3, B), add)
        return P.adjust(same_le(eq), add(h, g), add(add(h0, g0), twice(zero)))
    given = use(many(perm, (y, hyp(LT(y, u))), (x, hyp(LT(x, u)))), hyp(sh))
    law = cases(given, answer(False), answer(True))
    initial = intro_all(bounds, intros([sh, *[ts[0].f for ts in tests]], law))
    difference(arg(root.f), initial.f)
    root = use(root, initial)

    def top(i, p):
        v = hyp(position0(templates[i], vv(2956, 3), [n, zero, p]))
        lp = hyp(LT(p, suc(c)))

        def supplied0(ls, data):
            known = use(at(inst(data, zero, proj(hyp(pre[17]), 0)), p), v)
            proof = at(inst(data, y, hyp(LT(y, u))), a)
            return intro_all([(y, u), (a, suc(c))], intro(arg(proof.f), trans(use(proof, hyp(arg(proof.f))), flip(known))))
        return v, get(signals[i][4], V(3385), supplied0)
    vp, tp = top(0, p)
    vq, tq = top(1, q)
    output = apply(root, tp, tq)
    value = P.adjust(output, p, add(q, mul(n, twice(slack))))
    return intro(perm.f, intro_all([(p, suc(c)), (q, suc(c))], intros([vp.f, vq.f], value)))


def prove():
    source = at(reuse.copy('dominance'), *ext)
    hs, whole = open0(source, 54)
    supplied, trees = split(whole)

    def make(lcode, data):
        group, dominates = split(data)
        a, b, d, e, mask = vv(3344, 5)
        signals = [fetch(group, args) for args in ([a, b], [d, e])]
        claim = xor_rule(supplied, signals, mask)
        paired = intro_all([(i, u) for i in [a, b, d, e]], gen(mask, claim))
        result = pack(group, dominates, paired)
        bound = W.expr[first0(W.expr[trees.f][2])][2]
        return give(Bex(code, bound, result.f), code, lcode, result)
    return gens(ext, intros(hs, pair(supplied, get(trees, code, make))))


if __name__ == '__main__':
    configure0(sys.argv[1])
    W.finish(prove())
