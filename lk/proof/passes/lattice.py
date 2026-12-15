"""Insert the masked values of the first generator into the second discrepancy lemma."""
from bond import *
import bond as B1


def prepare(path):
    init(path)
    global j, gates, bs, seq, clock, suffix, addr
    j = V(2910)
    bs = [(j, S.n), *B1.binders[1:]]
    seq = [a for a, _ in bs]
    clock = [S.width, B1.e, B1.u, S.c, *F.tl]
    suffix = [B1.y, *B1.ctx]
    addr = [*B1.allargs, B1.code, *seq]


def extract(record):
    entry = many(record, *[(a, hyp(LT(a, b))) for a, b in bs])
    ch, ready0 = open0(entry, 2)
    *clauses, leaf, step, roots = split(ready0, 13)
    for v in F.tl:
        roots = hyp(W.sub(cut_bex(roots.f), W.expr[roots.f][1], v))
    return ch, clauses, leaf, step, split(roots, 4)


def source():
    head = use(at(load_goal('bond'), *B1.allargs), load_goal('second'))
    guards, full = open0(head, 47)
    record = hyp(W.sub(cut_bex(full.f), W.expr[full.f][1], B1.code))
    return guards, extract(record)


def localmask(z, i, a):
    def fix(f):
        return W.sub(S.promote(U2.transform(f)), S.current, j)
    return fix(strip(z, i)), fix(act(z, i, a))


def substitute(contracts):
    _, clauses, leaf, step, roots = contracts
    trees = []
    for i in range(3):
        value = at(clauses[3 * i], *vv(2914, 4))
        trees.append(W.sub(cut_bex(value.f), V(1560), V(2918)))
    z, i, a = vv(2911, 3)
    strip0, field0 = localmask(z, i, a)

    @cache
    def mapper(k, b):
        try:
            op, args = parts(k)
        except (ValueError, AssertionError, IndexError):
            return R(k, b)
        if op in (0, 1, 2) and len(args) == 4:
            return position0(trees[op], vv(2914, 5), [*args, b])
        if b == W.Z:
            if op in (63, 64) and len(args) == 2:
                return W.sub(W.sub(strip0, z, args[0]), i, mul(S.q, args[1]) if op == 63 else args[1])
            if op == 5 and len(args) == 3:
                return position0(field0, [z, i, a], args)
        return R(k, b)
    return mapper


def result(host):
    guards, parts0 = source()
    proof = host('flipped', substitute(parts0))
    return at(proof, *S.outer[:-1], j)


def inspect0():
    guards, parts0 = source()
    _, clauses, leaf, step, roots = parts0
    pre, rule = open0(result(load_goal), 27)
    fs, answer = open0(at(rule, *clock), 14)
    print('pre', [guards.index(f) if f in guards else (i, show(f, 3)) for i, f in enumerate(pre)])
    print('remaining', [(i, x.f == fs[i]) for i, x in enumerate([hyp(guards[9]), *clauses, None, step, roots[-1]]) if x])
    z = V(2112)
    expected = allbody(fs[11])
    for v in suffix:
        expected = W.sub(cut_bex(expected), W.expr[expected][1], v)
    found = inst(leaf, z, hyp(LT(z, B1.u))).f
    print('leaf', expected == found, flush=True)
    if found != expected:
        difference(expected, found)


if __name__ == '__main__':
    prepare(sys.argv[1])
    if len(sys.argv) == 2:
        inspect0()
    else:
        probe = len(sys.argv) > 3
        pr = result(load_goal if probe else expand.copy)
        writegoal(All(addr, pr.f), sys.argv[2])
        if not probe:
            W.finish(gens(addr, pr))
