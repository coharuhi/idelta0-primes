"""One mask per step of a signed path. No root comparison is assumed."""
from pieces import *
from blocks_of_terms import choose_all
from shifted_sign import elims
from large_normal import setup_normal
import pairednodes as PN, inst as expand, emit_lk
from halves import change


def boot(path):
    sys.setrecursionlimit(30000)
    start(path)
    global n, u, k, y, l, r, a, b, d, v, s, t, Z, O, move, j, L, cap, fee, lim, z, mask, idx, ry, rz, vals, mid, lower, loss
    n, u, k, y, l, r, a, b, d, v, s, t = vv(3300, 12)
    Z, O = W.Z, W.O
    PN.u, PN.Z = u, Z
    move, j, L, cap, fee, z, mask, idx, ry, rz = vv(1700, 10)
    lim = suc(cap)
    vals, mid, lower = vv(1710, 8), vv(1718, 2), vv(1720, 8)
    loss = mul(n, twice(twice(fee)))


def tag(i, m, j, k, y, x):
    return R(sums.address(114 + i, [m, j, k, y]), x)


def clauses(m, j, n, cap, fee):
    lim = suc(cap)

    def items(i):
        def node(*args):
            return tag(i, m, j, *args)
        return [Ball(k, suc(n), Ball(y, u, Bex(a, lim, node(k, y, a)))),
            every([(k, n), (y, u), (l, u), (r, u), (a, lim), (b, lim), (d, lim)],
               [PN.adjacent(k, y, l, r), node(suc(k), y, a), node(k, l, b), node(k, r, d)], pairlaw(a, b, d, fee)),
            every([(y, u), (z, u), (a, lim), (b, lim)], [node(n, y, a), node(n, z, b)], EQ(a, b))]
    return [*items(0), *items(1)]


def source(m, L, n, cap, fee):
    return Ball(j, suc(L), conj(*clauses(m, j, n, cap, fee)))


def slots(m, j, k, y, z, vs):
    return [tag(i % 2, m, (j if i < 4 else suc(j)), k, (y if i % 4 < 2 else z), a) for i, a in enumerate(vs)]


def budget(vs, cost):
    a, b, c, d = [Signed(*vs[i:i + 2]) for i in range(0, 8, 2)]
    return (c + d + nat(twice(cost)) - a - b).nonneg()


def ordered(m, j, mask, cap):
    return every([(y, u), (z, u), *[(p, suc(cap)) for p in vals]],
        [change(u, mask, y, z), *slots(m, j, Z, y, z, vals)], budget(vals, Z))


def paths(m, L, cap):
    return Ball(j, L, Bex(mask, u, ordered(m, j, mask, cap)))


def endpoint(m, i, j, h, cap, price, vs):
    f, g = Signed(*vs[:2]), Signed(*vs[2:])
    return every([(v, suc(cap)) for v in vs], [tag(p % 2, m, i if p < 2 else j, h, Z, v) for p, v in enumerate(vs)], (g + nat(price) - f).nonneg())


def dyadic():
    def edit(x, y):
        return EQ(x, mask) if y == Z else R(x, y)
    dy = hyp(Y.dy(u))
    exists = proj(proj(use(at(expand.copy('xormask', edit), u), dy), 0), 0)
    return exists, expand.copy('commute', edit)


def level(tree, masklaw, exists, comm, br, derive):
    def goal(k, cost):
        return every([(y, u), (z, u), *[(p, lim) for p in vals]],
                [change(u, mask, y, z), *slots(move, j, k, y, z, vals)], budget(vals, cost))

    def inv(k):
        return IF(LE(k, n), goal(k, mul(k, twice(twice(fee)))))
    start0 = flip(P.identity_eq(mul(Z, twice(twice(fee))), Z))
    base = intro(LE(Z, n), rw(start0, lambda c: goal(Z, c), masklaw))
    up = hyp(LE(suc(k), n))
    lk = lt_le(at(D.gt, k), up)
    low = lt_trans(lk, at(D.gt, n))
    ly, lz = hyp(LT(y, u)), hyp(LT(z, u))
    now = use(hyp(inv(k)), weak_lt(lk))
    edges = hyp(change(u, mask, y, z))
    bs = [(p, hyp(LT(p, lim))) for p in vals]
    curr = list(map(hyp, slots(move, j, suc(k), y, z, vals)))
    child = list(map(hyp, slots(move, j, k, y, z, vals)))

    def side(i):
        return tree[i // 4][3 * (i % 2):3 * (i % 2) + 3]

    def branch(ll, lr, hit):
        # Left child is the same word. Transport the right child by the mask.
        lhs, right0 = split(hit)

        def new(lrz, hit2):
            def twirl(ld, claim):
                loc, ch = split(claim)
                other = apply(at(comm, u, idx, y, ry, z, rz), ch, edges, hit2)
                return give(-W.expr[-PN.adjacent(k, z, z, rz)][2], idx, ld, pair(loc, other))
            edgez = pair(refl(z), get(right0, idx, twirl))
            edgey = pair(refl(y), right0)

            def atword(i, right):
                if i % 4 < 2:
                    return (ry, lr) if right else (y, ly)
                return (rz, lrz) if right else (z, lz)

            def gather(bounds, reads):
                a0 = list(zip(lefts, bounds[:8]))
                b0 = list(zip(lower, bounds[8:]))
                pre = apply(many(now, (y, ly), (z, lz), *a0), edges, *reads[:8])
                post = apply(many(now, (ry, lr), (rz, lrz), *b0), hit2, *reads[8:])
                local = []
                for i in range(8):
                    word = atword(i, False)
                    step = many(side(i)[1], (k, lk), word, word, atword(i, True), bs[i], a0[i], b0[i])
                    law = apply(step, edgey if i % 4 < 2 else edgez, curr[i], reads[i], reads[8 + i])
                    local.append(proj(law, (i // 4) ^ (i % 2)))
                result = budget(vals, mul(suc(k), twice(twice(fee))))
                high, low0 = D.data(hyp(result))
                end = Y.halve_le(derive(twice(low0), twice(high), *[hyp(p.f) for p in [pre, post, *local]]))
                for p in [pre, post, *local]:
                    end = cut(p, end)
                return end
            reads = [(vs0[i], many(side(i)[0], (k, low), atword(i, rt))) for rt, vs0 in [(0, lefts), (1, lower)] for i in range(8)]
            return choose_all(reads, gather)
        return get(inst(exists, ry, lr), rz, new)
    lefts = vv(1730, 8)
    # The left children need separate eigenvariables from the parent.
    # Their position, however, is the unchanged suffix.
    step = wrap_ex(many(br, (k, lk), (y, ly)), [l, ry], branch)
    step = intro(up.f, intro_all([(y, u), (z, u), *[(p, lim) for p in vals]], intros([edges.f, *[v.f for v in curr]], step)))
    return use(at(induction(k, inv(k), base, step), n), pa(15, n))


def prove():
    br = hyp(PN.changegraph(branches(), PN.edge0))
    src = hyp(source(move, L, n, cap, fee))
    track = hyp(paths(move, L, cap))
    dy = hyp(Y.dy(u))
    pos = proj(dy, 0)
    exists, comm = dyadic()
    _, _, derive = setup_normal()

    def invariant(j):
        return IF(LE(j, L), endpoint(move, Z, j, n, cap, mul(j, loss), vals[:4]))
    bs = [(p, hyp(LT(p, lim))) for p in vals[:4]]

    def nodes(j):
        return [hyp(tag(i % 2, move, Z if i < 2 else j, n, Z, p)) for i, p in enumerate(vals[:4])]

    def claim(j):
        return Signed(*vals[2:4]) + nat(mul(j, loss)) - Signed(*vals[:2])

    def close(hs, p):
        return intro_all([(p, lim) for p in vals[:4]], intros([h.f for h in hs], p))
    start0 = split(inst(src, Z, at(D.zgt, L)), 6)
    initial = nodes(Z)

    def const(tree, i, s1, s2, b0, b1, p, q):
        return apply(many(tree[2 + 3 * i], s1, s2, b0, b1), p, q)
    eqs = [const(start0, i, (Z, pos), (Z, pos), bs[i], bs[i + 2], initial[i], initial[i + 2]) for i in range(2)]
    base = intro(LE(Z, L), close(initial, derive(claim(Z).m, claim(Z).p, same_le(eqs[0]), same_le(flip(eqs[1])))))
    more = hyp(LE(suc(j), L))
    lj = lt_le(at(D.gt, j), more)
    old = use(hyp(invariant(j)), weak_lt(lj))
    data = [split(inst(src, i, li), 6) for i, li in [(j, lt_trans(lj, at(D.gt, L))), (suc(j), le_lt(more, at(D.gt, L)))]]
    hs = nodes(suc(j))

    def fresh(_, test):
        result = level(data, test, exists, comm, br, derive)
        print('paired induction', W.proofs, flush=True)

        def root(lz, hit):
            def gather(bounds, ps):
                mbs = list(zip(mid, bounds[:2]))
                zbs = list(zip(lower, bounds[2:]))
                at0 = apply(many(old, *bs[:2], *mbs), *hs[:2], *ps[:2])
                paired = apply(many(result, (Z, pos), (z, lz), *mbs, *zbs[:2], *bs[2:], *zbs[2:]), hit,
                   *ps[:4], *hs[2:], *ps[4:])
                eqs = []
                for i in range(4):
                    where = (mbs + bs[2:])[i]
                    p = (ps[:2] + hs[2:])[i]
                    eq = flip(const(data[i // 2], i % 2, (Z, pos), (z, lz), where, zbs[i], p, ps[i + 2]))
                    eqs.append(same_le(flip(eq) if i in (0, 3) else eq))
                want = claim(suc(j))
                return Y.halve_le(derive(twice(want.m), twice(want.p), paired, at0, at0, *eqs))
            reads = [(v, many(data[group][3 * (i % 2)], (n, at(D.gt, n)), (word, lt))) for i, (group, v, word, lt) in enumerate(
                [(0, x, Z, pos) for x in mid] + [(i // 2, x, z, lz) for i, x in enumerate(lower[:4])])]
            return choose_all(reads, gather)
        return get(inst(exists, Z, pos), z, root)
    step = intro(more.f, close(hs, get(inst(track, j, lj), mask, fresh)))
    out = use(at(induction(j, invariant(j), base, step), L), pa(15, L))
    return gens([n, u, move, L, cap, fee], intros([dy.f, br.f, src.f, track.f], out))


if __name__ == '__main__':
    boot(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
