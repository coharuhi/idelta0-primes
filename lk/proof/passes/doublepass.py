"""One fixed seed list gives the two-pass row inequality for every legal second row."""
from lattice import *
import lattice as L


def prove(host):
    proof = use(at(host('bond'), *B1.allargs), host('second'))
    guards, whole = open0(proof, 47)
    pre, rule = open0(at(host('lattice'), *L.addr), 27)
    fs, inequality = open0(at(rule, *L.clock), 14)
    bindings = [(v, hyp(LT(v, t))) for v, t in L.bs]
    row = bindings[0][1]
    nu = hyp(guards[41])
    lu = proj(hyp(guards[17]), 0)
    limits = [p for v, p in bindings[1:4]] + [lu, lu]

    def make(lcode, record):
        changes, statement = open0(many(record, *bindings), 2)
        *clauses, leaf, step, roots = split(statement, 13)

        def final(l0, l1, l2, values):
            *character, universal = split(values, 4)
            z = V(2112)
            below = hyp(LT(z, B1.u))
            goal = allbody(fs[11])
            target = inst(leaf, z, below)
            realized = intro_all([(z, B1.u)], intro_exists(goal, list(zip(L.suffix, limits)), target))
            supplies = [hyp(guards[9]), *clauses, realized, step, universal]
            assert len(supplies) == len(fs)
            answer = inequality
            for i, a in enumerate(supplies):
                if fs[i] != a.f:
                    difference(fs[i], a.f)
                answer = cut(a, answer)
            answer = cut(lt_trans(row, nu), answer)
            body = pack(*character, answer)
            for v, lt in reversed(list(zip(F.tl, [l0, l1, l2]))):
                body = give(Bex(v, suc(S.c), body.f), v, lt, body)
            return body
        conclusion = wrap_ex(roots, F.tl, final)
        claim = intro_all(L.bs, intros(changes, conclusion))
        size = W.expr[first0(W.expr[whole.f][2])][2]
        return give(Bex(B1.code, size, claim.f), B1.code, lcode, claim)
    result = get(whole, B1.code, make)
    both = [*guards]
    for f in pre[:26]:
        if f not in both:
            both.append(f)
    return gens(B1.allargs, intros(both, result))


if __name__ == '__main__':
    prepare(sys.argv[1])
    probe = len(sys.argv) > 3
    proof = prove(load_goal if probe else reuse.copy)
    writegoal(proof.f, sys.argv[2])
    if not probe:
        W.finish(proof)
