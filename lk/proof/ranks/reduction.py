"""One conditional implication to the relational doubling target with all scalar budgets instantiated."""
from precision import *


def prove():
    Z, O = W.Z, W.O
    b, q, Q, J, I, L, K, r = IB.b, IB.q, IB.Q, IB.J, IB.I, IB.L, IB.K, IB.r
    j, i, p, v, g, h, T = IB.j, IB.i, IB.p, IB.v, IB.g, IB.h, IB.T
    fee = V(976)
    z = V(965)
    D0, C, A, e = sizes(q, fee)
    IB.A0, IB.C0, IB.e, IB.d = A, C, e, fee
    IB.cap, IB.room = suc(A), twice(mul(IB.ss, A))
    IB.iv = [*IB.ip, (v, IB.cap)]
    frame = [*AC.guards[:6], LT(mul(AC.high, A), AC.frm[1]), LE(IB.ss, AC.high)]
    strong = [LE(num(12), q), LT(Z, fee), LE(suc(J), q)]
    pos, lo, hi, _, pi, pl = global0()
    numeric = [pos, lo, hi, pi, pl]
    good = hyp(LT(Z, b))
    a, t = vv(3402, 2)
    f = child(j, i, p)
    legal = every([(a, q), (g, K)], [], conj(LT(head(i, a), I), LT(append(p, g), L), valid(j, head(i, a), append(p, g))))
    local0 = every([(a, q), (t, IB.cap), (T, suc(IB.room))], [f(a, t), passing(j, a, T)], budget0(q, fee, T, t, z))
    index = [(j, J), *IB.iv]
    hx = [valid(suc(j), i, p), root(suc(j), i, p, v)]
    branch = every(index, hx, conj(array_tests(q, f), legal, local0, covers(q, f, e)))
    rs = suc(IB.ss)
    sizes0 = [LT(Z, r), LE(b, mul(Q, r)), LE(mul(Q, r), add(b, Q))]
    supply = hyp(every([(r, rs)], sizes0, conj(btests(), branch, *setup0())))
    pre = apply(at(reuse.copy('precision'), q, fee, J), *map(hyp, strong))
    low, posA, delta, price, rule = split(pre, 5)
    base, step, valid0, exists, lower = split(apply(inst(supply, r, hyp(LT(r, rs))), *map(hyp, sizes0)), 5)
    avail, closed, proj0, sub = split(apply(many(step, *[(a, hyp(LT(a, k))) for a, k in index]), *map(hyp, hx)), 4)
    inner = [(a, q), (t, IB.cap), (T, suc(IB.room))]
    flags = [f(a, t), passing(j, a, T)]
    raw = apply(many(proj0, *[(a, hyp(LT(a, k))) for a, k in inner]), *map(hyp, flags))
    estimate = use(inst(at(rule, t), T, hyp(LT(T, suc(IB.room)))), raw)
    project = intro_all(inner, intros(flags, estimate))
    standard = intro_all(index, intros(hx, pack(avail, closed, project, sub)))
    assert standard.f == stests()
    ready = intro_all([(r, rs)], intros(sizes0, pack(base, standard, valid0, exists, lower)))
    target = use(at(reuse.copy("conditional"), b), good)
    rule0 = at(target, *IB.frm, V(977), q, Q, J, I, L, K, A, C, e, fee)
    result = apply(rule0, *map(hyp, frame), low, delta, price, hyp(pos), hyp(lo), hyp(hi), posA, hyp(pi), hyp(pl), ready)
    assert result.f == IF(IB.totality, IB.collision)
    return gen(b, intro(good.f, gens([*IB.frm, V(977), q, Q, J, I, L, K, fee], intros([*frame, *strong, *numeric, supply.f], result))))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
