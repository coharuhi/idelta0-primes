"""Supply the three genuine masked second-pass tests at every legal pair of suffixes."""
from latewire import *
import latewire as L2


def init(path):
    boot(path)
    pose()
    global y, y0, y1, ex, ey, e, code, j, ctx, u, group, h0, allargs, binders
    y, y0, y1, ex, ey, e, code, j, ctx, u, group, h0 = L2.y, L2.y0, L2.y1, L2.ex, L2.ey, L2.e, L2.code, L2.j, L2.ctx, L2.u, L2.group, L2.h0
    allargs = [*S.g, e, F.word, F.amount]
    binders = [(j, S.n), *[(v, u) for v in [y, ex, ey, y0, y1]]]


def prove():
    host = load_goal('second')
    gs, out = family(host)
    n = S.n
    q, r = S.q, S.r
    pre, changed, data = wired(expand.copy)
    projection = expand.copy('projected', insert_hard(S.hard))
    z, X, t, x, T0 = map(V, [2112, 2114, 2115, 2120, 2121])
    seed = V(2316)
    nu = hyp(LT(n, u))
    lk = hyp(LT(j, n))
    up0 = le_lt(D.discard(j, n, lk), nu)
    low0 = lt_trans(lk, nu)
    lz, lX, lt, lx, lT, ls = [hyp(LT(f, h)) for f, h in zip([z, X, t, x, T0, seed], [u, r, q, r, q, u])]
    low = many(at(data, z), (X, lX), (t, lt), (x, lx), (T0, lT))
    needed, view = open0(low, 2)
    actions, match = open0(at(view, seed), 1)

    def salt0(i, b):
        return S.mask0(i, X, t) if b == W.Z else R(i, b)

    def rename(i):
        return i + 2200 if 1200 <= i <= 1203 else i
    perm = expand.copy('xormask', salt0, rename)
    possible = inst(proj(proj(use(at(perm, u), hyp(gs[17])), 0), 0), z, lz)

    def got(lcode, record):
        proof = cut(low0, cut(up0, resolve(record)))
        *standard, base0, local, top = split(proof, 13)
        acts, gate = open0(at(base0, z, X, t, seed), 3)
        difference(actions[0], acts[2])
        gate = cut(lz, cut(ls, gate))
        rows0 = split(match, 3)
        gates = split(gate, 3)

        def at0(i):
            v = V(2600 + 2 * i)
            b = suc(up(q, 8))
            l = hyp(LT(v, b))
            conditions, read0 = open0(inst(gates[i], v, l), 1)
            asks, link = ready(projection, seed, i)
            assert all(f in gs for f in asks)
            other = combine_iff(link, rows0[i])
            use0, use1 = split(other)
            yes, no = split(read0)
            leaf0 = -W.expr[use1.f][1]
            g0 = use(yes, use(use1, hyp(leaf0)))
            nn = prove_by_contra(-W.expr[use0.f][1], use(use0, hyp(-W.expr[use0.f][1])), hyp(-leaf0))
            g1 = use(no, nn)
            verdict = pair(intro(leaf0, g0), intro(-leaf0, g1))
            return intro_all([(v, b)], intros(conditions, verdict))
        verdict = pack(*[at0(i) for i in range(3)])

        def produce(ls0, bits):
            difference(bits.f, acts[2])
            return cut(ls0, cut(bits, verdict))
        final = get(possible, seed, produce)
        all_ = intro_all([(z, u), (X, r), (t, q), (x, r), (T0, q)], intros(needed, final))
        achievement = pack(*standard, all_, local, top)
        rule = intro_all(binders, intros(changed, achievement))
        return give(Bex(code, W.expr[first0(W.expr[out.f][2])][2], rule.f), code, lcode, rule)
    answer = get(out, code, got)
    req = [*gs, nu.f, *[f for f in pre if f not in gs and f != lk.f]]
    return gens(allargs, intro(host.f, intros(req, answer)))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())
