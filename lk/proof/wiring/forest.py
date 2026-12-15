"""Install the three hybrid tests and their common mask in the seed-tree proof."""
from layoutwire import *
import layoutwire as L0, trio
from common_anchor import unpack_pair


def configure():
    global h, B, U, m, K, Z, O, M, N, J, Q, n, w, s, cur, params, limit, context, u, q, r, control, code0, addr, yy, base
    h, B, U, m, K, Z, O = A.h, A.B, A.U, A.m, A.K, W.Z, W.O
    M, N, J, Q = C.params
    n, w, s, cur = C0.n, C0.w, C0.s, C0.cur
    params = C0.params
    limit = C0.limit
    context = B0.context
    u = BB.u
    q, r = D0.q, D0.r
    control = vv(3110, 4)
    code0 = V(3114)
    addr = [*A.pars, q, *params[6:], *BB.params[4:-1], V(3071), *context]
    yy = vv(3071, 3)
    base = vv(3120, 5)


def slot_replace(a, b):
    try:
        v, xs = parts(a)
    except (ValueError, AssertionError, IndexError):
        return R(a, b)
    if v == 9 and len(xs) == 1:
        return BB.place(xs[0], b)
    if v == 4 and len(xs) == 1:
        return position0(read(code0, xs[0], b), A.pars, control)
    return R(a, b)


def transform(f):
    @cache
    def visit(k):
        if k < 0:
            return -visit(-k)
        if not W.masks[k]:
            return k
        op, *xs = W.expr[k]
        if op == 'v':
            return k
        if op == 'R':
            return slot_replace(*[visit(x) for x in xs])
        return W.syntax(op, *map(visit, xs))
    return W.sub(W.sub(visit(f), M, mul(r, q)), B0.u, u)


def insert(a, b):
    if b in [Z, O, suc(O)]:
        k = [Z, O, suc(O)].index(b)
        return transform(prefix_test(cur if k else suc(cur), a, yy[k]))
    if b == suc(suc(O)):
        try:
            i, j = unpack_pair(a)
            x, t = unpack_pair(j)
        except (ValueError, AssertionError, IndexError):
            return R(a, b)
        return transform(scatter(PP.write_pair(q, t, x), i))
    return R(a, b)


def theorem():
    must, wire = open0(at(reuse.copy('layoutwire'), *addr), 26)
    needed, leaves = open0(at(proj(wire, 0), *control, code0, N), 8)
    q0 = mul(r, q)
    args = [*control, *base[:4], N, base[4], code0, limit, suc(span.up(q, 8)), q, r]
    # The frames are present in each substituted test. Rename the old physical
    # variables before inserting it, and instantiate once the binders are gone.
    def rename(i):
        if 1200 <= i <= 1203:
            return i + 2200
        if 2600 <= i <= 2606:
            return i + 800 + 10
        return i
    result = at(expand.copy('trio', insert, rename), *args)
    flags, proof = open0(result, 15)
    assert flags[:8] == needed

    def go(l0, l1, data):
        *standard, base0, local, top = split(proof, 13)
        z, X, t, x, T0 = map(V, [2112, 2114, 2115, 2120, 2121])
        seed = V(2316)
        lz, lX, lt, lx, lT, ls = [hyp(LT(f, h)) for f, h in zip([z, X, t, x, T0, seed], [N, r, q, r, q, N])]
        low = many(at(data, z), (X, lX), (t, lt), (x, lx), (T0, lT))
        needed, view = open0(low, 2)
        actions, match = open0(at(view, seed), 1)
        acts, gate = open0(at(base0, z, X, t, seed), 3)
        if actions[0] != acts[2]:
            raise ValueError(('mask', show(actions[0], 6), show(acts[2], 6)))
        gate = cut(lz, cut(ls, gate))
        rows = split(match, 3)
        gates = split(gate, 3)

        def at0(i):
            v = V(3410 + 2 * i)
            b = suc(span.up(q, 8))
            l = hyp(LT(v, b))
            conditions, read0 = open0(inst(gates[i], v, l), 1)
            use0, use1 = split(rows[i])
            yes, no = split(read0)
            leaf0 = -W.expr[use1.f][1]
            g0 = use(yes, use(use1, hyp(leaf0)))
            nn = prove_by_contra(-W.expr[use0.f][1], use(use0, hyp(-W.expr[use0.f][1])), hyp(-leaf0))
            g1 = use(no, nn)
            verdict = pair(intro(leaf0, g0), intro(-leaf0, g1))
            return intro_all([(v, b)], intros(conditions, verdict))
        verdict = pack(*[at0(i) for i in range(3)])

        def salt0(i, b):
            return transform(scatter(PP.write_pair(q, t, X), i)) if b == Z else R(i, b)

        def rename_mask(i):
            return i + 2200 if 1200 <= i <= 1203 else i
        perm = expand.copy('xormask', salt0, rename_mask)
        dy = hyp(Y.dy(N))
        possible = inst(proj(proj(use(at(perm, N), dy), 0), 0), z, lz)

        def produce(ls0, bits):
            assert bits.f == acts[2]
            return cut(ls0, cut(bits, verdict))
        final = get(possible, seed, produce)
        all_ = intro_all([(z, N), (X, r), (t, q), (x, r), (T0, q)], intros(needed, final))
        achievement = pack(*standard, all_, local, top)
        return intro_exists(Bex(yy[1], u, Bex(yy[2], u, achievement.f)), [(yy[1], l0), (yy[2], l1)], achievement)
    initial = wrap_ex(leaves, yy[1:], go)
    return gens([*addr, *control, code0, N, *base], intros([*must, *flags, Y.dy(N)], initial))


if __name__ == '__main__':
    start(sys.argv[1])
    configure()
    W.finish(theorem())
