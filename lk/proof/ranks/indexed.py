"""Install a single graph for estimates. Deduce available index ranges by arithmetic descent."""
from domains import *
from precision import sizes, setup0, global0, budget0, num
import uniform as U


def prove():
    Z, O = W.Z, W.O
    b, q, Q, J, L, K, r = IB.b, IB.q, IB.Q, IB.J, IB.L, IB.K, IB.r
    I = Q
    j, i, p, v, g, h, T = IB.j, IB.i, IB.p, IB.v, IB.g, IB.h, IB.T
    fee = V(976)
    z = V(965)
    D0, C, A, e = sizes(q, fee)
    IB.I = Q
    IB.A0, IB.C0, IB.e, IB.d = A, C, e, fee
    IB.cap, IB.room = suc(A), twice(mul(IB.ss, A))
    IB.iv = [(i, Q), (p, L), (v, IB.cap)]
    frame = [*AC.guards[:6], LT(mul(AC.high, A), AC.frm[1]), LE(IB.ss, AC.high)]
    strong = [LE(num(12), q), LT(Z, fee), LE(suc(J), q)]
    pos, lo, hi, _, pi, pl = global0()
    good = hyp(LT(Z, b))
    a, t = vv(3402, 2)
    U.scope = valid0

    def sub0(f):
        return PN.changegraph(f, U.edit)
    f = child(j, i, p)
    local0 = every([(a, q), (t, IB.cap), (T, suc(IB.room))], [f(a, t), passing(j, a, T)], budget0(q, fee, T, t, z))
    index = [(j, J), *IB.iv]
    hx = [valid(suc(j), i, p), root(suc(j), i, p, v)]
    branch = every(index, hx, conj(array_tests(q, f), local0, covers(q, f, e)))
    rs = suc(IB.ss)
    sizes0 = [LT(Z, r), LE(b, mul(Q, r)), LE(mul(Q, r), add(b, Q))]
    supply = hyp(sub0(every([(r, rs)], sizes0, conj(btests(), branch, *setup0()[1:]))))
    base, step, exists, lower = split(apply(inst(supply, r, hyp(LT(r, rs))), *map(hyp, sizes0)), 4)
    hx = list(map(sub0, hx))
    avail, project, sub = split(apply(many(step, *[(a, hyp(LT(a, k))) for a, k in index]), *map(hyp, hx)), 3)
    dom = reuse.copy('domains')
    topQ, downQ = split(at(dom, q, J, Q))
    topL, downL = split(at(dom, K, J, L))
    endQ, endL = hyp(endrank(q, J, Q)), hyp(endrank(K, J, L))
    l1, p1, first = split(use(topQ, endQ), 3)
    l2, p2, second = split(use(topL, endL), 3)
    ctx = context0()
    origin = intro_exists(valid0(ctx, J, Z, Z), [(O, l1), (O, l2)], pack(pair(first, second), p1, p2))
    h0, h1 = vv(1020, 2)
    lj, la, lg = hyp(LT(j, J)), hyp(LT(a, q)), hyp(LT(g, K))
    target0 = valid0(ctx, j, head(i, a), append(p, g))

    def derive0(lw, ls, body):
        widths, li, lp = split(body, 3)
        w0, w1 = split(widths)
        m1, b1, k1, u1 = split(apply(at(downQ, j, h0, i, a), lj, li, la, w0), 4)
        m2, b2, k2, u2 = split(apply(at(downL, j, h1, p, g), lj, lp, lg, w1), 4)
        legal = intro_exists(target0, [(mul(q, h0), m1), (mul(K, h1), m2)], pack(pair(u1, u2), b1, b2))
        return pack(k1, k2, legal)
    legal = intro_all([(a, q), (g, K)], wrap_ex(hyp(hx[0]), [h0, h1], derive0))
    standard = intro_all(index, intros(hx, pack(avail, legal, project, sub)))
    ready = intro_all([(r, rs)], intros(sizes0, pack(base, standard, origin, exists, lower)))
    print('domains', W.proofs, flush=True)
    rule = use(at(expand.copy('reduction', U.edit), b), good)
    actual = at(rule, *IB.frm, V(977), q, Q, J, I, L, K, fee)
    above = lambda l: D.from_succ(O, W.expr[D.data(l)[1]][1], l)
    positiveQ = lt_le(pa(6), above(l1))
    positiveL = lt_le(pa(6), above(l2))
    result = apply(actual, *map(hyp, [*frame, *strong]), positiveQ, hyp(lo), hyp(hi), positiveQ, positiveL, ready)
    assert result.f == IF(IB.totality, IB.collision)
    need = [*frame, *strong, lo, hi, endQ.f, endL.f, supply.f]
    return gen(b, intro(good.f, gens([*IB.frm, V(977), q, Q, J, L, K, fee], intros(need, result))))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
