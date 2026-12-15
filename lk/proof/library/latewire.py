from second import *
import second as S


def keys():
    return [*S.g[:13], F.word, F.amount, *S.g[15:23]]


def pose():
    global h0, y, y0, y1, ex, ey, e, code, ctx, u, group, j
    u = S.coarse[2]
    h0 = keys()
    y, y0, y1 = F.y, F.y0, F.y1
    ex, ey = F.context[:2]
    e = V(3180)
    code = F.code
    j = S.current
    ctx = [ex, ey, W.Z, W.Z]
    group = [(suc(j), y, ex, ey), (j, y0, ex, ey), (j, y1, ex, ey)]


def family(host):
    return open0(at(host, *S.g, e, *h0), 41)


def wired(host):
    atom = insert_hard(S.hard)
    pre, wire = open0(at(host('freeplacements', atom), *S.params, y, *ctx), 26)
    more, leaves = open0(proj(wire, 1), 1)
    changes, conclusion = open0(at(leaves, y0, y1), 2)
    return [*pre, *more], changes, conclusion


def ready(host, seed, index):
    proof = at(host, *S.params, *group[index], seed)
    return open0(proof, 17)


def resolve(record):
    return many(at(record, j), *[(x, hyp(LT(x, u))) for args in group for x in args])


def inspect():
    gs, out = family(load_goal('trial'))
    remainder = hyp(W.sub(cut_bex(out.f), W.expr[out.f][1], code))
    result = resolve(remainder)
    *standard, base0, local, top = split(result, 13)
    pre, change0, data = wired(load_goal)
    print('pre', [(i, gs.index(f)) if f in gs else (i, show(f, 3)) for i, f in enumerate(pre)])
    z, X, t, x, T0 = map(V, [2112, 2114, 2115, 2120, 2121])
    seed = V(2316)
    ls = [(v, hyp(LT(v, h))) for v, h in zip([X, t, x, T0], [S.r, S.q, S.r, S.q])]
    needed, view = open0(many(at(data, z), *ls), 2)
    actions, match = open0(at(view, seed), 1)
    acts, gate = open0(at(base0, z, X, t, seed), 3)
    difference(actions[0], acts[2])
    for i, leaf in enumerate(split(match, 3)):
        v = V(3410 + 2 * i)
        conditions, read0 = open0(at(split(gate, 3)[i], v), 2)
        asks, link = ready(load_goal('projected', insert_hard(S.hard)), seed, i)
        print('asks', [(gs + pre).index(f) if f in gs + pre else show(f, 3) for f in asks])
        difference(arg(first0(read0.f)), arg(first0(link.f)))
        difference(arg(first0(leaf.f)), rest0_or(link.f))
    print('matched')


def rest0_or(f):
    return tail(first0(f))


if __name__ == '__main__':
    boot('/dev/null')
    pose()
    inspect()
