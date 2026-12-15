"""Supply width and budget tapes at the physical radix of the two designs."""
from price import *
import price as C0, tight, ranks


def init3(path):
    global Z, O, h, B, U, m, K, pars, unit, low, block, threshold, dbl
    init2(path)
    Z, O, h, B, U, m, K, pars = A.Z, A.O, A.h, A.B, A.U, A.m, A.K, A.pars
    ranks.Z, ranks.O = Z, O
    unit, low, block, threshold, dbl = C0.unit, C0.low, C0.block, C0.threshold, C0.dbl


def init_vars():
    global x, p, q, y, g, J, N, physical, require, hs, ph, hq, hx, high, bigq, dyq, top
    x, p, y, g, J = vv(2410, 5)
    q = suc(p)
    N = mul(up(q, 5), q)
    require = [*T.frame, LE(threshold, x), LE(x, h), LT(O, q), Y.dy(q), LE(q, up(x, 11))]
    hs = list(map(hyp, require))
    hx, high, bigq, dyq, top = hs[4:]
    plow = pa(6)
    for _ in range(10):
        plow = twice_pos(plow)
    ph = lt_le(lt_le(lt_le(plow, climb(plow, 3)), hx), high)
    hq = le_le(top, powerbound(high, 11))
    tight.C.m = up(q, 6)
    phys, frame, req = tight.space(h, q, [B, U, m])
    _, b, _, _, u, r = phys
    big0 = proj(frame[2], 1)

    def pay(pr):
        return cut(ph, cut(hq, pr))
    ready = [pay(a) for a in [proj(frame[0], 1), proj(frame[1], 0), big0, proj(frame[3], 0)]]
    physical = ([h, b, u, r], ready)


def positive_width(wseq, lJ, bigN, nb, hb):
    w = V(2418)
    vs, facts = physical
    _, b, u, r = vs
    exclude = hyp(EQ(Z, J))

    def take(lw, tape):
        a, _, c = split(tape, 3)
        f = apply(at(reuse.copy('tape'), *vs), *facts)
        single = split(f, 4)[2]
        low = lt_trans(bigN, nb)
        c0 = rw(flip(exclude), lambda k: myread(w, k, N), c)
        eq = apply(many(single, (w, lw), (Z, at(D.zgt, h)), (O, low), (N, nb)), a, c0)
        return L(eq, bigN)

    def myread(w, k, d):
        pr = read(w, k, d)
        for t, v in zip(pars, vs):
            pr = W.sub(pr, t, v)
        return pr
    zero = get(wseq, w, take)
    return caseZero(J, lambda e: reject(zero, LT(Z, J)), lambda pos: pos)


def prove():
    init_vars()
    vs, facts = physical
    _, b, u, r = vs
    small = at(reuse.copy('price'), x)
    choose, prices = split(small)
    qpos = proj(dyq, 0)
    prod = Y.products()

    def tensor(a, b):
        l, r = [D.data(proj(j, 0))[1] for j in (a, b)]
        return use(at(use(at(prod, l), a), r), b)
    q32 = dyq
    for _ in range(5):
        q32 = tensor(q32, q32)
    dn = tensor(q32, dyq)
    bigN = lt_le(bigq, D.factor(proj(q32, 0), q))
    hB = lt_trans(hs[0], H(flip(hs[1]), at(D.gt, m)))
    a0, b0 = ph, proj(hs[2], 0)
    for _ in range(20):
        hB = span.sq_strict(hB, a0, b0)
        a0, b0 = span.pos2(a0), span.pos2(b0)
    l0 = le_le(prod_bound(pa(15, up(q, 5)), climb(qpos, 5)), powerbound(hq, 6))
    pos = ph
    for _ in range(17):
        pos = span.pos2(pos)
    nb = le_lt(le_le(l0, climb(pos, 3)), hB)
    xb = le_lt(le_le(high, climb(ph, 20)), hB)
    pm = pa(6)
    for _ in range(20):
        pm = twice_pos(pm)

    def take_y(ly, record):
        dy, lo, fit, wide = split(record, 4)
        width, small, scale = split(apply(at(prices, y, q), dy, lo, fit, wide, qpos, top), 3)
        yx = D.from_succ(y, x, ly)
        yb = le_lt(yx, xb)
        py = proj(dy, 0)
        a = apply(at(reuse.copy('paired'), *vs, y, N), *facts, dy, yb, dn, nb, le_le(small, high), width)

        def got_g(lg, seqs):
            sy, find, scale0 = split(seqs, 3)
            gy = D.from_succ(g, y, lg)

            def got_J(lJ, sz):
                w = D.from_succ(J, mul(block, g), lJ)
                jx = le_le(w, le_le(P.scale(block, gy), small))
                jp = positive_width(sz, lJ, bigN, nb, xb)
                n = rows(J)
                roof = mul(n, y)
                ny = apply(at(scale, g, J), gy, w)
                seqn = use(at(scale0, n), le_lt(ny, xb))
                px = twice_pos(jp)
                pn = L(pa(9, alphabet(J)), D.mul_l(lt_le(px, D.in_sum(twice(J), twice(twice(J)))), jp))
                nx = le_le(right(pa(12, y, n), D.factor(py, n)), ny)
                mx = le_le(right(pa(12, y, block), D.factor(py, block)), small)
                plow = pa(6)
                for _ in range(10):
                    plow = twice_pos(plow)
                huge = lt_le(lt_le(lt_le(at(D.gt, O), begin()), climb(plow, 3)), hx)
                info = pack(dy, sy, sz, seqn, jp, jx, pn, nx, ny, pm, mx, huge, hq)
                return give(Bex(J, suc(mul(block, g)), info.f), J, lJ, info)
            found = get(find, J, got_J)
            return give(Bex(g, suc(y), found.f), g, lg, found)
        result = get(a, g, got_g)
        return give(Bex(y, suc(x), result.f), y, ly, result)

    def begin():
        v = twice(O)
        le = pa(15, v)
        for _ in range(9):
            le, v = le_le(le, D.in_sum(v, v)), twice(v)
        return le
    return gens([*pars, x, p], intros(require, get(use(choose, hx), y, take_y)))


if __name__ == '__main__':
    init3(sys.argv[1])
    W.finish(prove())
