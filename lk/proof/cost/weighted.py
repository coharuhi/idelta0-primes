"""Refine the recovery theorem by computing, rather than postulating, the row values."""
from locate import guards_of, parts, expand
from actual import *
import product as P0
import reuse, sys


def init0(path, depth):
    global n, q, s, a, frame, h, d, mean, bank, B, U, scale, g, m, params, y, rad, base, tag
    P0.start(path, False)
    S.Z, S.O = W.Z, W.O
    n, q, s = P0.n, P0.q, P0.s
    a = P0.Scalar.__new__(P0.Scalar)
    P0.Array.__init__(a, s, q, P0.ps, P0.pq)
    for t in range(depth):
        a = P0.Square(a, t)
    frame = [V(451), V(452), V(480), V(500), V(481), V(482)]
    h, d, mean, bank, y = map(W.V, [553, 554, 582, 3700, 555])
    B = frame[3]
    rad, m = a.r, a.m
    scale = mul(rad, q)
    params = [*frame, n, s, h, d, mean, bank]


def flag(i, t):
    return AND(LT(i, m), LT(t, q))


def weight(x, w):
    return R(address(31, [x]), w)


def valid(y, i, t, v):
    x, w = vs(3750, 2)
    return Bex(x, rad, Bex(w, B, conj(a.hit(y, i, t, x), weight(x, w), EQ(v, mul(rad, w)))))


def entry(y, i, t, v):
    return clamp(flag(i, t), v, valid(y, i, t, v))


def mapper(x, b):
    try:
        key, args = parts(x)
    except (ValueError, AssertionError, IndexError):
        return R(x, b)
    if key == 20:
        return entry(*args, b)
    return R(x, b)


def mapped(depth):
    return gens(params, intros([P0.field0.f, P0.ps.f, P0.side.f],
        pack(*split(apply(at(reuse.copy('array' + str(1 << depth)), n, s), P0.field0, P0.ps, P0.side), 4),
             at(expand.copy('recover' + str(1 << depth), mapper), *params))))


def row_values(hyps, chart):
    total, single = chart[:2]
    all_w, cap_w, uniq_w = map(hyp, hyps[40:43])
    fits = hyp(hyps[44])
    assert fits.f == LT(mul(rad, twice(q)), B)
    ly = hyp(LT(y, a.Y))

    def wbound(x, w, lw, gw):
        high = use(inst(at(cap_w, x), w, lw), gw)
        return D.times_l(a.pr, high)

    def forward(i, t, li, lt0):
        return many(total, (y, ly), (t, lt0), (i, li))

    def exists(i, t):
        v = V(1560)
        out = Bex(v, B, entry(y, i, t, v))
        inside = flag(i, t)
        li, lt0 = split(hyp(inside))
        x, w = vs(3760, 2)

        def got(lx, point):
            def got_w(lw, gw):
                u = mul(rad, w)
                data = intro_exists(valid(y, i, t, u), [(x, lx), (w, lw)], pack(point, gw, refl(u)))
                read = pair(intro(inside, data), otherwise(-inside, EQ(u, W.Z)))
                return give(out, u, le_lt(wbound(x, w, lw, gw), fits), read)
            return get(at(all_w, x), w, got_w)
        yes = get(forward(i, t, li, lt0), x, got)
        no = pair(otherwise(inside, valid(y, i, t, W.Z)), intro(-inside, refl(W.Z)))
        absent = give(out, W.Z, proj(hyp(hyps[5]), 0), no)
        return decide(inside, yes, absent)

    def upper(i, t, v, graph):
        inside = flag(i, t)
        info = use(proj(graph, 0), hyp(inside))
        x, w = vs(3760, 2)

        def seen(lx, lw, data):
            pt, gw, eqn = split(data, 3)
            return right(pa(14, rad, q, q), left(flip(eqn), wbound(x, w, lw, gw)))
        absent = use(proj(graph, 1), hyp(-inside))
        return decide(inside, wrap_ex(info, [x, w], seen), left(flip(absent), pa(5, twice(scale))))

    def transport(i, t, x, v, r, li, lt0, lx, lr, gv, gr, pt):
        info = use(proj(gv, 0), pair(li, lt0))
        xx, ww = vs(3762, 2)

        def seen(lxx, lww, data):
            p0, g0, e = split(data, 3)
            same = apply(many(single, (y, ly), (t, lt0), (i, li), (xx, lxx), (x, lx)), p0, pt)
            g1 = rw(same, lambda a0: weight(a0, ww), g0)
            equal = apply(many(at(uniq_w, x), (ww, lww), (r, lr)), g1, gr)
            return trans(e, lift(equal, lambda t0: mul(rad, t0)))
        return wrap_ex(info, [xx, ww], seen)

    def agree(i, t, v, r, gv, gr):
        inside = flag(i, t)
        li, lt0 = split(hyp(inside))
        x, w = vs(3760, 2)

        def seen(lx, lw, data):
            p0, g0, e = split(data, 3)
            return trans(e, flip(transport(i, t, x, r, w, li, lt0, lx, lw, gr, g0, p0)))
        active = wrap_ex(use(proj(gv, 0), hyp(inside)), [x, w], seen)

        def void(g):
            return use(proj(g, 1), hyp(-inside))
        return decide(inside, active, trans(void(gv), flip(void(gr))))

    def close0(body):
        return intro_all([(y, a.Y)], body)

    def core(i, t):
        v, r = vs(1570, 2)
        gv, gr = [hyp(entry(y, i, t, z)) for z in [v, r]]
        ub = intro_all([(v, B)], intro(gv.f, upper(i, t, v, gv)))
        unique = intro_all([(v, B), (r, B)], intros([gv.f, gr.f], agree(i, t, v, r, gv, gr)))
        return [close0(gens([i, t], p)) for p in (exists(i, t), ub, unique)]
    facts = dict(zip((16, 17, 18), core(*vs(1550, 2))))
    i, t = vs(506, 2)
    v, r = vs(2600, 2)
    g = hyp(entry(y, i, t, v))
    facts[25] = close0(intro_all([(i, m), (t, n), (v, B)], intro(g.f, upper(i, t, v, g))))
    j, k = vs(650, 2)
    i, x, z = vs(603, 3)
    box = [(j, n), (k, q)]

    def prove_transport(t, lt0, x):
        li, lx, lr = hyp(LT(i, m)), hyp(LT(x, rad)), hyp(LT(r, B))
        gv, gr, pt = hyp(entry(y, i, t, v)), hyp(weight(x, r)), hyp(a.hit(y, i, t, x))
        tr = transport(i, t, x, v, r, li, lt0, lx, lr, gv, gr, pt)
        body = gen(v, intros([LT(v, B), gv.f], gen(r, intros([lr.f, gr.f, pt.f], tr))))
        return close0(intro_all(box, intro(-EQ(k, j), intro_all([(i, m), (x, rad)], body))))
    facts[48] = prove_transport(j, lt_trans(hyp(LT(j, n)), at(D.gt, n)), x)
    facts[49] = prove_transport(k, hyp(LT(k, q)), z)
    return facts


def finish(depth, from_cache):
    body = at(reuse.copy('mapped' + str(1 << depth)) if from_cache else mapped(depth), *params)
    facts = split(apply(body, P0.field0, P0.ps, P0.side), 5)
    hyps, pr = guards_of(facts[-1])
    assert len(hyps) == 63
    proofs = row_values(hyps, facts)
    for idx, f in proofs.items():
        assert f.f == hyps[idx], (idx, show(f.f, 7), show(hyps[idx], 7))
        pr = cut(f, pr)
    keep = [f for j, f in enumerate(hyps) if j not in proofs]
    return gens(params, intros(keep, pr))


if __name__ == '__main__':
    depth = int(sys.argv[2])
    init0(sys.argv[1], depth)
    W.finish(finish(depth, '--cached' in sys.argv))
