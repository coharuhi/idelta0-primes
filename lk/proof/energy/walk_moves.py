"""Install all eight signed paths in the variance transfer proof."""
from signed_wires import *
import signed_wires as SW
import pairednodes as PN


def init1(path):
    init(path)
    global n, u, Z, O, move, j, L, cap, fee, lim, mask, idx, vals, loss, width, two, vs, caps, errors, prices, pars
    Z, O = W.Z, W.O
    move, j, L, cap, fee = vv(1700, 5)
    vals, loss = SM.vals, SM.loss
    width = V(1760)
    two = twice(O)
    n = twice(add(width, two))
    u = SM.u
    vs = vv(1480, 54)
    caps, errors, prices = vv(1400, 27), vv(1430, 27), vv(1662, 12)
    pars = [width, u, *vv(1660, 2), *vv(1300, 2), *vv(1304, 2)]


def motion(s):
    val = [Z, O]
    if s >= 4:
        return [O, numeral(s - 4)]
    p, r = divmod(s, 2)
    return [add(width, val[p]), suc(val[1 - p]), val[1 - r], val[r]]


def edits(t, v):
    code, args = PN.locate(t)
    if code is not None and 66 <= code < 98 and len(args) == 2:
        i, w = divmod(code - 66, 4)
        return tag(w % 2, numeral(i), Z if w < 2 else motion(i)[0], *args, v)
    return R(t, v)


def present(vals):
    return [*vals[:3], *vals[19:]]


def prove():
    conditions = [Y.dy(u), *layout(n)]
    common = list(map(hyp, conditions))
    main = expand.copy('walk_transfer', edits)
    print("relocated", W.proofs, flush=True)
    links = reuse.copy('signed_wires')

    def include(xs):
        return [*xs[:3], *[xs[3 + 2 * (i // 2)] for i in range(16)], *xs[19:]]
    cost0 = [mul(motion(i)[0], mul(n, twice(twice(errors[3 + 2 * i])))) for i in range(8)]
    allprices = [*cost0, *prices[8:]]
    raw = at(main, n, *pars[1:], *include(caps), *include(errors), *allprices)
    wk = []
    targets = []
    for i in range(8):
        tag0 = numeral(i)
        cap, fee = caps[3 + 2 * i], errors[3 + 2 * i]
        branch, sh, fl = split(apply(at(links, n, u, tag0, cap, fee), *common), 3)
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
        hs, cmp = elims(stmt, 2)
        conditions.extend(hs)
        src = hyp(hs[1])
        for h, lt in [(Z, at(D.zgt, length)), (length, at(D.gt, length))]:
            data = split(inst(src, h, lt), 6)
            wk.extend([data[0], data[1], data[3], data[4]])
        cells = vs[6 + 4 * i:10 + 4 * i]
        targets.append(intro_all([(v, suc(cap)) for v in cells], many(cmp, *[(v, hyp(LT(v, suc(cap)))) for v in cells])))
    print("paths", W.proofs, flush=True)
    raw = apply(raw, proj(common[0], 0), branch)
    free, raw = elims(raw, 12)
    raw = apply(raw, *wk)
    after, raw = elims(raw, 33)
    raw = apply(raw, *targets)
    params = [*pars, *caps[:3], *caps[3:19:2], *caps[19:], *errors[:3], *errors[3:19:2], *errors[19:], *prices[8:]]
    return gens(params, intros([*conditions, *free, *after], raw))


if __name__ == '__main__':
    init1(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
