"""Replace universal root characterizations by a total, single-valued graph."""
from metered import *
import metered as M2


def prove():
    joint = load_goal('doublepass')
    pre, whole = open0(at(joint, *B1.allargs), 51)
    zero = W.Z
    meter = at(reuse.copy('metered'), *B1.allargs)
    u, j, y, a, b = M2.u, M2.j, M2.y, M2.a, M2.b

    def meter0(k, y):
        return split(apply(at(meter, M2.code, k, y, a, b), *map(hyp, pre)), 3)
    v = V(2399)

    def rate(k, y, v):
        av = meter0(k, y)[0].f
        return W.sub(cut_bex(av), W.expr[av][1], v)

    def make(lcode, record):
        observations = gens([j, y, a, b], pack(*meter0(j, y)))
        binders = [(i0, hyp(LT(i0, t))) for i0, t in L.bs]
        rules, triples = open0(many(record, *binders), 2)

        def final(lp, lq, lr, stats):
            *roots, out = split(stats, 4)
            args = [(suc(j), y), (j, B1.y0), (j, B1.y1)]

            def recover(i):
                rule = at(inst(roots[i], zero, proj(hyp(pre[17]), 0)), v)
                lhs = arg(rule.f)

                def recover0(lv, raw):
                    required = pair(intro(arg(first0(lhs)), raw), intro(arg(rest0(lhs)), raw))
                    difference(lhs, required.f)
                    eq = use(rule, required)
                    return move(eq, lambda t: rate(*args[i], t), raw)
                return get(meter0(*args[i])[0], v, recover0)
            rates = [recover(i) for i in range(3)]
            result = pack(*rates, out)
            for x, lt in reversed(list(zip(F.tl, [lp, lq, lr]))):
                result = give(Bex(x, suc(S.c), result.f), x, lt, result)
            return result
        data = wrap_ex(triples, F.tl, final)
        step = intro_all(L.bs, intros(rules, data))
        claim = pair(observations, step)
        bound = W.expr[first0(W.expr[whole.f][2])][2]
        return give(Bex(M2.code, bound, claim.f), M2.code, lcode, claim)
    return gens(B1.allargs, intro(joint.f, intros(pre, get(whole, M2.code, make))))


if __name__ == '__main__':
    declare(sys.argv[1])
    W.finish(prove())
