"""Both directions of a lazy mean step on the same signed path trees."""
from walk_moves import *
import walk_moves as WM, mean_propagate as PR


def setup_state(path):
    init1(path)
    global Z, O, width, n, u, cap, fee, lim, two, vs, y, j, k, L, slot, w, pc, words, idx
    Z, O, width, n, u, cap, fee, two = WM.Z, WM.O, WM.width, WM.n, WM.u, WM.cap, WM.fee, WM.two
    vs = vv(1480, 34)
    y, k = V(3303), V(3302)
    j = V(1701)
    w, pc, words, idx = SW.w, SW.pc, SW.words, SW.idx
    lim = suc(cap)


def time0(i, k, y, v):
    return R(sums.address(23 + i, [k, y]), v)


def cell(i, k, y, v):
    if i < 2:
        return time0(1 - i, k, y, v)
    h, r = divmod(i - 2, 4)
    return tag(r % 2, numeral(h), Z if r < 2 else motion(h)[0], k, y, v)


def exchange(t, v):
    code, args = PN.locate(t)
    if code in [114, 115] and len(args) == 4:
        return tag(115 - code, *args, v)
    return R(t, v)


def swap_coherence(i, original, derive):
    y, z = words
    if i < 4:
        bs = [(j, motion(i)[0]), (y, u), (z, u), (w, u)]
    else:
        bs = [(y, u), (z, u), (idx, u)]
    args = [(v, hyp(LT(v, b))) for v, b in bs]
    hs = [(v, hyp(LT(v, lim))) for v in pc]
    ps = vv(1860, 4)
    q = intro_all([(p, lim) for p in ps], many(original, *args, *[(p, hyp(LT(p, lim))) for p in ps]))
    q = many(q, *[hs[v ^ 1] for v in range(4)])
    pre, q = elims(q, 6)
    prem = [*pre[:2], *[pre[2 + (v ^ 1)] for v in range(4)]]
    x = Signed(*pc[:2]) - Signed(*pc[2:])
    result = D.anti(derive(x.p, x.m, same_le(flip(q))), derive(x.m, x.p, same_le(q)))
    return intro_all([*bs, *[(p, lim) for p in pc]], intros(prem, result))


def price():
    return mul(n, mul(add(numeral(88), mul(numeral(16), width)), fee))


def loads(links, common, i):
    br, sh, fl = split(apply(at(links, n, u, numeral(i), cap, fee), *common), 3)
    length, *args = motion(i)
    if i < 4:
        delta, p, q = args
        ge = [pa(5, O) if a == Z else pa(15, O) for a in [p, q]]
        eq = hyp(EQ(p, q))
        bad = D.L(eq, pa(6)) if p == Z else H(eq, pa(6))
        sep = prove_by_contra(eq.f, bad, pa(15, q))
        stmt = apply(at(sh, length, *args), P.identity_eq(twice(add(length, delta)), n), *ge, sep)
    else:
        slot = args[0]
        below = P.adjust(D.in_sum(suc(slot), numeral(7 - i)), suc(slot), twice(two))
        le = P.adjust(D.in_sum(twice(two), twice(width)), twice(two), n)
        stmt = use(at(fl, slot), lt_le(at(D.gt, slot), le_le(below, le)))
    return br, stmt


def prove():
    conditions = [Y.dy(u), *layout(n)]
    common = list(map(hyp, conditions))
    links = [reuse.copy('signed_wires'), expand.copy('signed_wires', exchange)]
    _, _, derive = setup_normal()
    wk = []
    targets = [[], []]
    bs = [(v, hyp(LT(v, lim))) for v in vs]
    vertex = [hyp(cell(i, n, Z, v)) for i, v in enumerate(vs)]
    leaves = [hyp(cell(i, Z, y, v)) for i, v in enumerate(vs)]
    for i in range(8):
        br, positive = loads(links[0], common, i)
        _, negative = loads(links[1], common, i)
        cond, lo = elims(positive, 2)
        conditions.extend(cond)
        test, src = map(hyp, cond)
        length = motion(i)[0]
        jj = hyp(LT(j, suc(length)))
        swapped = split(inst(src, j, jj), 6)
        dual = intro_all([(j, suc(length))], pack(*swapped[3:], *swapped[:3]))
        hi = apply(negative, swap_coherence(i, test, derive), dual)
        for h, lt in [(Z, at(D.zgt, length)), (length, at(D.gt, length))]:
            data = split(inst(src, h, lt), 6)
            wk.extend([data[0], data[1], data[3], data[4]])
        for direction, pr in enumerate([lo, hi]):
            ids = [2 + 4 * i + (v ^ direction) for v in range(4)]
            targets[direction].append(apply(many(pr, *[bs[v] for v in ids]), *[vertex[v] for v in ids]))
    print('motion bounds', W.proofs, flush=True)
    total = PR.total(PR.weighted_terms(vs))
    leaf = hyp(every([(y, u), *[(v, lim) for v in vs]], [p.f for p in leaves], total.zero()))
    eq = apply(many(leaf, (y, hyp(LT(y, u))), *bs), *leaves)
    full = [*[(v, lim) for v in vs]]

    def direction(rev):
        def edit(t, v):
            code, args = PN.locate(t)
            if code is not None and 60 <= code < 94 and len(args) == 2:
                return cell((code - 60) ^ rev, *args, v)
            return R(t, v)
        main = at(expand.copy('mean_propagate', edit), n, u, Z, *([cap] * 17), *([fee] * 17))
        pre, main = elims(use(main, br), 4)
        if not rev:
            conditions.extend(pre)
        else:
            assert pre == conditions[-2:] + conditions[-4:-2]
        order = [i ^ rev for i in range(len(vs))]
        main = apply(main, *[wk[2 * (i - 2) + h] for i in order[2:] for h in range(2)])
        goal = -W.expr[main.f][1]
        # Introduce the universal leaf in the correct order, swapping its variables with fresh names.
        fresh = vv(1870, 34)

        def reorder(pr):
            ff = [(v, hyp(LT(v, lim))) for v in fresh]
            tmp = intro_all([(v, lim) for v in fresh], many(pr, *ff))
            return many(tmp, *[bs[i] for i in order])
        rel = apply(reorder(inst(hyp(goal), y, hyp(LT(y, u)))), *[leaves[i] for i in order])
        proof = derive(*reversed(D.data(rel)), same_le(eq if rev else flip(eq)))
        q = intro_all([(y, u), *full], intros([p.f for p in leaves], proof))
        # Reorder the leaf quantifiers into the tree order requested by the propagation template.
        if rev:
            cur = reorder(inst(q, y, hyp(LT(y, u))))
            hs, cur = elims(cur, len(vs))
            q = intro_all([(y, u), *full], intros([hs[i] for i in order], cur))
        current = apply(reorder(inst(use(main, q), Z, proj(common[0], 0))), *[vertex[i] for i in order])
        X, Y = vs[rev], vs[1 - rev]
        rhs = add(mul(numeral(16), X), price())
        left0 = mul(numeral(16), Y)
        allfacts = [current, *targets[rev]]
        result = derive(left0, rhs, *[hyp(p.f) for p in allfacts])
        for p in allfacts:
            result = cut(p, result)
        return result
    both0 = pair(direction(0), direction(1))
    pos = proj(common[0], 0)
    for i in range(33, 1, -1):
        src = many(wk[2 * (i - 2)], (n, at(D.gt, n)), (Z, pos))
        both0 = get(src, vs[i], lambda lt, g: cut(lt, cut(g, both0)))
    part = intro_all(full[:2], intros([g.f for g in vertex[:2]], both0))
    return gens([width, u, cap, fee], intros([*conditions, leaf.f], part))


if __name__ == '__main__':
    setup_state(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
