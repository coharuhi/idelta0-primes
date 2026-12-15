"""Fix one seed list before choosing the current row, suffix or context."""
from forest import *
from price import rows
from price import rep, alphabet, climb, powerbound, up, prod_bound
from seedcost import power6


def prove():
    h, b, u, r = A.pars
    q, J, c = vv(2395, 3)
    word = V(2398)
    base = list(map(hyp, T.frame))
    positive = hyp(LT(W.Z, h))
    dy = hyp(Y.dy(q))
    qh = hyp(LE(q, up(h, 11)))
    high = hyp(LE(J, h))
    credit = hyp(LE(c, up(q, 7)))
    R0 = up(q, 5)
    N = mul(R0, q)
    total = power6(up(N, 20))
    length = mul(alphabet(rep(W.O, 20)), J)
    square = reuse.copy('square')
    pp = positive
    phb = lt_trans(base[0], H(flip(base[1]), at(D.gt, r)))
    frame = base
    for _ in range(20):
        phb = span.sq_strict(phb, pp, proj(frame[2], 0))
        pp = span.pos2(pp)
        frame = split(apply(at(square, h, b, u, r), *frame), 4)
        b, u, r = mul(b, b), mul(u, u), add(mul(b, r), r)
    pq = proj(dy, 0)
    product = Y.products()

    def above(a, b):
        x, y = [D.data(proj(j, 0))[1] for j in (a, b)]
        return use(at(use(at(product, x), a), y), b)
    big = dy
    for _ in range(5):
        big = above(big, big)
    dn = above(big, dy)
    nsmall = le_le(prod_bound(pa(15, R0), climb(pq, 5)), powerbound(qh, 6))
    pos = positive
    for _ in range(17):
        pos = span.pos2(pos)
    nb = le_lt(le_le(nsmall, climb(pos, 3)), phb)
    fitting = apply(at(reuse.copy('seedcost'), h, q), positive, pq, qh)
    original = at(reuse.copy('seedlength'), h, b, u, r, J, N)
    p = apply(original, *frame, dn, high, nb)
    current = V(3053)
    ws, ds = vv(3051, 2)
    where = hyp(LT(ws, mul(b, u)))
    source = -W.expr[p.f][1]
    trace0 = hyp(W.sub(-W.expr[-W.expr[source][2]][2], W.expr[source][1], ws))
    supplied = give(source, ws, where, trace0)
    design = [h, b, u, r]
    *data, number, width, top, tape = split(use(p, supplied), 8)
    height = h
    for _ in range(23):
        height, b, u, r = twice(height), mul(b, b), up(u, 2), add(mul(b, r), r)
    pc = pq
    for _ in range(7):
        pc = span.pos2(pc)
    limit = le_lt(le_le(credit, D.factor(pc, up(q, 7))), at(D.gt, up(q, 8)))
    rowcount = rows(J)
    block = rep(W.O, 20)
    prefix = [*design, q, J, alphabet(block), rowcount, ws, ds, current, *BB.params[4:-1], V(3071), *B0.context]
    args = [*prefix, height, b, u, r, word, total, *A.pars, c]
    fs, src = open0(at(reuse.copy('freeforest'), *args), 42)
    pj = hyp(LT(W.Z, J))

    def alphapos(pos):
        z = twice_pos(pos)
        a = D.data(z)[1]
        return lt_le(z, D.in_sum(a, twice(a)))
    pn = L(pa(9, alphabet(J)), D.mul_l(alphapos(pj), pj))
    blockpos = pa(6)
    for _ in range(20):
        blockpos = twice_pos(blockpos)
    common = [*frame, high, where, nb, trace0, pn, alphapos(blockpos), pj, None, None, dy, *([None] * 12)]

    def got(lw, trace1):
        supports = [*common, *data, width, lw, top, trace1, *base, positive, fitting, limit, number]
        assert len(supports) == len(fs)
        proof = src
        for i, v in enumerate(supports):
            if v is None:
                continue
            if fs[i] != v.f:
                raise ValueError((i, show(fs[i], 6), show(v.f, 6)))
            proof = cut(v, proof)
        result = pack(*data, number, width, top, trace1, intro_all([(current, rowcount)], gens(prefix[18:], proof)))
        return give(Bex(word, mul(b, u), result.f), word, lw, result)
    conclusion = get(tape, word, got)
    conditions = [*T.frame, positive.f, dy.f, qh.f, high.f, pj.f, credit.f, where.f, trace0.f,
                fs[11], *fs[14:26]]
    return gens([*A.pars, q, J, c, *prefix[8:10], *prefix[11:18]], intros(conditions, conclusion))


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(prove())
