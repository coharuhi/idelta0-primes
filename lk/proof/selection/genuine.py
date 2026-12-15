"""Insert Horner tests and use the exact agreement count for repetitions."""
import passing as Pass, slots as A0, factor as F
from selected import *


def init():
    global bank, poly, n, q, s, d, params, old, proofs, conditions, physical, size, side, alpha, single, lt_d
    Pass.init_pass()
    n, q, s, d = C.n, C.q, C.s, C.h
    smooth.Z, smooth.O = W.Z, W.O
    smooth.a, smooth.c, smooth.k = vs(240, 3)
    ranks.Z, ranks.O = W.Z, W.O
    physical, proofs, side = space(Pass.h, q, [Pass.b, Pass.u, Pass.m])
    poly, alpha = vs(464, 2)
    old = [poly, q, alpha, n]
    bank = mul(q, alpha)
    params = [*Pass.params[:-1], poly, alpha]
    bl.setup()
    bl.h, bl.B, bl.U, bl.VV = old
    bl.K = bank
    A0.h, A0.q, A0.U, A0.m = old
    F.K = A0.K = bank
    F.Z, A0.Z = W.Z, W.Z
    F.O, A0.O = W.O, W.O
    A0.read = F.read = bl.read
    conditions = span.frame(*old)
    lt_d = hyp(LT(d, suc(poly)))
    tape = apply(at(reuse.copy('tape'), *old), *map(hyp, conditions))
    single = split(tape, 4)[2]
    cmp = bounds(q, n, proj(C.P0.field0, 0))

    def lt(t):
        return le_lt(cmp(t, span.up(q, 8)), at(D.gt, span.up(q, 8)))
    size = [*proofs, lt(W.O), cmp(n, C.m), lt(mul(n, W.O)), weak_lt(lt(q))]


def starts(p):
    return bl.read(p, d, W.O)


def label(z, v):
    return R(address(33, [z]), v)


def anchor(z, v):
    a = V(3990)
    return AND(label(z, v), Ball(a, v, -label(z, a)))


def valid(z, j, p):
    c, v = vs(3991, 2)
    return Bex(c, bank, Bex(v, q, conj(A0.trace(p, suc(j), c, d), bl.read(c, d, v), anchor(z, v))))


def real(y, r, t):
    j, z = vs(3993, 2)
    x = tagged(24, y)
    return conj(IF(x, starts(t)), IF(starts(t), x),
                Ball(j, n, Ball(z, C.m, IF(incident(y, r, z, j), valid(z, j, t)))))


def eligible0(y, r, j, p):
    z = V(3702)
    return AND(-tagged(24, y), Bex(z, C.m, conj(incident(y, r, z, j), Pass.criterion(y, r, p), valid(z, j, p), starts(p))))


def translate(a, b):
    if b != W.Z:
        return R(a, b)
    try:
        tag, xs = parts(a)
    except (ValueError, AssertionError, IndexError):
        return R(a, b)
    fn = {26: real, 28: valid, 29: starts}.get(tag)
    return fn(*xs) if fn else R(a, b)


def unique_label(z, v, w, l, r):
    a, b = split(l)
    c, e = split(r)
    return tri(v, w, lambda h: absurd(a, inst(e, v, h), EQ(v, w)), lambda eq: eq,
                         lambda h: absurd(c, inst(b, w, h), EQ(v, w)))


def agreements(z, j, p, t, ok_p, ok_t):
    a, v, b, w = vs(3995, 4)
    goal = F.agree(p, t, suc(j), d)

    def first(la, lv, data):
        tp, dp, ap = split(data, 3)

        def second(lb, lw, info):
            tt, dt, at_ = split(info, 3)
            eq = unique_label(z, v, w, ap, at_)
            same = intro_exists(A0.eq(d, a, b), [(v, lv), (w, lw)], pack(dp, dt, eq))
            return intro_exists(goal, [(a, la), (b, lb)], pack(tp, tt, same))
        return wrap_ex(ok_t, [b, w], second)
    return wrap_ex(ok_p, [a, v], first)


def starts_one(p, t, lp, lt, pre, one):
    a, b = vs(3995, 2)

    def digit(la, lb, data):
        va, vb, e = split(data, 3)
        same = apply(many(single, (p, lp), (d, lt_d), (W.O, proj(C.P0.field0, 0)), (a, la)), one, va)
        return rw(flip(trans(same, e)), lambda x: bl.read(t, d, x), vb)
    return wrap_ex(inst(pre, d, at(D.gt, d)), [a, b], digit)


def positive_match():
    y, j, z, r, p = map(V, [555, 556, 557, 558, 3705])
    axes = [(y, C.a.Y), (j, n), (z, C.m), (r, C.m), (p, bank)]
    a, b, c = map(hyp, [incident(y, r, z, j), real(y, r, p), tagged(24, y)])
    one, _, agree = split(b, 3)
    fits = use(many(agree, (j, hyp(LT(j, n))), (z, hyp(LT(z, C.m)))), a)
    return intro_all(axes, intros([a.f, b.f, c.f], pair(fits, use(one, c))))


def repetition(exists):
    y, r, j, p, x, t, z, i = map(V, [555, 558, 507, 509, 2600, 3999, 3702, 1016])

    def insert(a, b):
        if b != W.Z:
            return R(a, b)
        try:
            key, args = parts(a)
        except (ValueError, AssertionError, IndexError):
            return R(a, b)
        return eligible0(y, r, args[0], p) if key == 11 else R(a, b)
    f = expand.copy('counted', insert)
    f = apply(at(f, *old), *map(hyp, conditions), C.P0.field0)
    f = apply(at(f, *physical), *size)

    def elig(i):
        return eligible0(y, r, i, p)
    axis = [(y, C.a.Y), (r, C.m), (j, n), (p, bank)]
    lp = hyp(LT(p, bank))
    trues = many(exists, *[(v, hyp(LT(v, t))) for v, t in axis[:2]])
    selected = hyp(elig(j))
    no, passing = split(selected)
    one = get(passing, z, lambda l, data: split(data, 4)[3])

    def consider(lt, info):
        _, true, match = split(info, 3)
        pref = A0.pre(suc(d), p, t)
        valid_one = starts_one(p, t, lp, lt, hyp(pref), one)
        diff = prove_by_contra(pref, use(true, valid_one), no)

        def meet(lz, data):
            inc, _, yes, _ = split(data, 4)
            yes0 = use(many(match, (i, hyp(LT(i, n))), (z, lz)), inc)
            return agreements(z, i, p, t, yes, yes0)
        cover = intro_all([(i, n)], intro(elig(i), get(proj(hyp(elig(i)), 1), z, meet)))
        return apply(many(f, (d, lt_d), (p, lp), (t, lt)), diff, cover)
    price = get(trues, t, consider)
    src = inst(price, x, hyp(LT(x, Pass.B)))
    graph = -W.expr[src.f][1]
    result = gen(x, intros([LT(x, Pass.B), graph, selected.f], use(src, hyp(graph))))
    return intro_all(axis, result)


def build():
    init()
    rename = dict(zip([840, 841, 553], range(4000, 4003)))
    src = expand.copy('passing', translate, lambda j: rename.get(j, j))
    hs, pr = guards_of(at(src, *Pass.params[:-1], bank))
    assert len(hs) == 19
    pos = positive_match()
    assert hs[13] == pos.f
    rep = repetition(hyp(hs[12]))
    assert hs[10] == rep.f, (show(hs[10], 9), show(rep.f, 9))
    pr = cut(pos, cut(rep, pr))
    pre = [*hs[:10], conditions[0], conditions[2], conditions[3], lt_d.f, hs[11], hs[12], *hs[14:]]
    return gens(params, intros(pre, cut(refl(q), pr)))


if __name__ == '__main__':
    C.init0(sys.argv[1], 5)
    W.finish(build())
