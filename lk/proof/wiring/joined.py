"""Simultaneous first-pass inequalities at all rows, with roots of the same family."""
from chosen import *


def prove(host):
    x = F.current
    params = constants()
    y, y0, y1 = F.y, F.y0, F.y1
    n = rows(F.J)
    c = F.c
    u = F.coarse[2]
    selected = host('chosen')
    applied = host('plantmix')
    pre, whole = open0(at(selected, *params), 25)
    layout, require = open0(at(applied, *F.params, F.code, y0, y1), 27)
    fs, inequality = open0(at(require, *F.clock), 14)
    credit = hyp(LE(n, u))
    row = hyp(LT(x, n))
    suffix = [y, *F.context]
    bounds = [hyp(LT(f, u)) for f in suffix]

    def make(lcode, record):
        *frame, forall = split(record, 9)
        entry = at(inst(forall, x, row), *suffix, y0, y1)
        changes, statement = open0(entry, 2)
        *clauses, leaf, step, roots = split(statement, 13)

        def final(l0, l1, l2, values):
            *character, universal = split(values, 4)
            z = V(2112)
            below = hyp(LT(z, F.N))
            goal = W.expr[-W.expr[-fs[11]][2]][2]
            target = inst(leaf, z, below)
            realized = intro_all([(z, F.N)], intro_exists(goal, list(zip(suffix, bounds)), target))
            supplies = [hyp(pre[9]), *clauses, realized, step, universal]
            assert len(supplies) == len(fs)
            proof = inequality
            for i, a in enumerate(supplies):
                if fs[i] != a.f:
                    difference(fs[i], a.f)
                proof = cut(a, proof)
            proof = cut(lt_le(row, credit), proof)
            body = pack(*character, proof)
            for v, lt in reversed(list(zip(F.tl, [l0, l1, l2]))):
                body = give(Bex(v, suc(c), body.f), v, lt, body)
            return body
        conclusion = wrap_ex(roots, F.tl, final)
        claim = gens([y0, y1], intros(changes, conclusion))
        rule = intro_all([(x, n), *[(v, u) for v in suffix]], claim)
        summary = pack(*frame, rule)
        return give(Bex(F.code, mul(F.treebase[1], F.treebase[2]), summary.f), F.code, lcode, summary)
    result = get(whole, F.code, make)
    both = [*pre, credit.f]
    for f in layout[:26]:
        if f not in both:
            both.append(f)
    return gens(params, intros(both, result))


if __name__ == '__main__':
    setup0(sys.argv[1])
    W.finish(prove(reuse.copy))
