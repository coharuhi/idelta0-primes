"""Pass from marginal drift and independent intersections to a local projection estimate.
Filter one section by earlier misses, avoiding a double short sum over ordered pairs.
"""
from section_sum import *
import section_sum as SS


def warm0(path):
    init_sections(path)
    for name in 'Z O N A g t k v w x y u r l a h b z T c G eq adj derive frm guard cap room limit slots M total dm pm pn prod dtot ptot'.split():
        globals()[name] = getattr(SS, name)
    global c, K, C, d, B, H, ceil, q, j, s, f, i, vals, T, R0, index, slim, frame
    q = N
    K, C, d, T, c, j, s, f, i = vv(1530, 9)
    B = mul(C, A)
    H = mul(K, A)
    ceil = suc(H)
    R0 = add(square(add(T, twice(d))), mul(B, d))
    vals = [*frm, q, M, A, g, K, C, d, T]
    index = [(c, q), (s, cap)]
    slim = every(index, [section(c, s)], LE(mul(C, s), add(T, twice(d))))
    frame = [*guard, slots.f, dm.f, LE(twice(O), q), LT(Z, B), LT(Z, K), LE(mul(C, mul(square(q), g)), d)]


def union(c, u):
    return literal(191, [c], u)


def filt(c, j, f):
    return literal(192, [c, j], f)


def pair0(c, j, i):
    return literal(193, [c, j], i)


def scale(x):
    return mul(K, x)


def value(x):
    return mul(C, x)


def weighted0(x):
    return scale(value(x))


def marginal():
    return every([*index, (f, ceil)], [section(c, s), filt(c, Z, f)], LE(weighted0(s), add(value(f), scale(d))))


def comparison_tests():
    return [every([(c, q), (f, ceil), (u, ceil)], [filt(c, Z, f), union(q, u)], LE(value(f), add(value(u), scale(d)))),
        every([(c, q), (j, c), (f, ceil), (h, ceil), (i, ceil)], [filt(c, j, f), filt(c, suc(j), h), pair0(c, j, i)],
              LE(value(f), add(add(value(h), mul(q, value(i))), scale(d)))),
        every([(c, q), (u, ceil), (w, ceil), (f, ceil)], [union(c, u), union(suc(c), w), filt(c, c, f)],
              LE(add(value(u), value(f)), add(value(w), scale(d))))]


def intersection_test():
    return IF(slim, every([(c, q), (j, c), (i, ceil)], [pair0(c, j, i)], LE(add(mul(B, value(i)), mul(B, K)), scale(R0))))


def supplies():
    return [Ball(c, suc(q), Bex(u, ceil, union(c, u))),
        every([(c, q), (j, suc(c))], [], Bex(f, ceil, filt(c, j, f))),
        every([(c, q), (j, c)], [], Bex(i, ceil, pair0(c, j, i)))]


def top_goal():
    return every([(u, ceil)], [union(q, u)], LE(value(u), scale(T)))


def reach(z, v):
    cube = mul(q, square(q))
    return LE(mul(q, value(v)), add(add(add(T, mul(q, d)), mul(cube, z)), mul(cube, d)))


def result(v):
    return Bex(z, suc(B), AND(LE(mul(B, z), R0), reach(z, v)))


def prove():
    whole = hyp(conj(*typed(root, total, A, g)))
    info = apply(at(reuse.copy('section_sum'), *frm, q, M, A, g), *map(hyp, guard), slots, dm, whole)
    supply, _, aggregate = split(info, 3)
    have, sole = split(supply)
    avail, only, zero, next0 = S.prefix(section, list(map(hyp, guard)), have, sole)

    def prefix(c, x):
        return S.scan(section, c, x)
    two, pos, pk, fee = map(hyp, frame[-4:])
    present, presentF, presentI = map(hyp, supplies())
    top = hyp(top_goal())
    drift = hyp(marginal())
    bound, strip, extend = map(hyp, comparison_tests())
    joint = hyp(intersection_test())
    lc, ls, lf, lh, li, lu, lw = map(hyp, [LT(c, q), LT(s, cap), LT(f, ceil), LT(h, ceil), LT(i, ceil), LT(u, ceil), LT(w, ceil)])
    target = hyp(section(c, s))

    def fil(j, lj):
        return many(presentF, (c, lc), (j, lj))

    def start(lf, hf):
        return apply(many(drift, (c, lc), (s, ls), (f, lf)), target, hf)

    def marginal0(lf, hf, lu, hu):
        p = apply(many(bound, (c, lc), (f, lf), (u, lu)), hf, hu)
        t = use(inst(top, u, lu), hu)
        return cancel_times(pk, derive(weighted0(s), scale(add(T, twice(d))), start(lf, hf), p, t))
    f0 = fil(Z, at(D.zgt, c))
    last = inst(present, q, at(D.gt, q))
    price = get(f0, f, lambda *xs: get(last, u, lambda *ys: marginal0(*xs, *ys)))
    lower = intro_all(index, intro(target.f, price))
    assert lower.f == slim
    pair_bound = use(joint, lower)
    threshold = apply(at(reuse.copy('cutoff'), C, A, K, R0), pos, pk)

    def work(lz, selected):
        h = V(1539)
        small, best = split(selected)
        cost = add(mul(q, scale(z)), scale(d))

        def shift(j):
            return add(scale(d), mul(j, cost))

        def inv(j):
            return IF(LE(j, c), every([(f, ceil)], [filt(c, j, f)], LE(weighted0(s), add(value(f), shift(j)))))

        def seal(j, proof):
            return intro(LE(j, c), intro_all([(f, ceil)], intro(filt(c, j, f), proof)))
        begin = seal(Z, adj(start(lf, hyp(filt(c, Z, f))), weighted0(s), add(value(f), shift(Z))))
        more = hyp(LE(suc(j), c))
        lj = lt_le(at(D.gt, j), more)
        old = use(hyp(inv(j)), weak_lt(lj))

        def push(lh, old0, li, item):
            left0 = use(inst(old, h, lh), old0)
            dis = use(many(pair_bound, (c, lc), (j, lj), (i, li)), item)
            ma = use(inst(best, i, li), dis)
            step = apply(many(strip, (c, lc), (j, lj), (h, lh), (f, lf), (i, li)), old0, hyp(filt(c, suc(j), f)), item)
            return derive(weighted0(s), add(value(f), shift(suc(j))), left0, step, P.scale(q, ma))
        new = get(fil(j, D.bounded_succ(weak_lt(lj))), h, lambda *xs: get(many(presentI, (c, lc), (j, lj)), i, lambda *ys: push(*xs, *ys)))
        iterate = induction(j, inv(j), begin, seal(suc(j), new))
        lower0 = use(at(iterate, c), pa(15, c))
        print("filtered", W.proofs, flush=True)
        fee0 = add(shift(q), scale(d))

        def up(c):
            return every([(x, limit), (w, ceil)], [prefix(c, x), union(c, w)],
                       LE(weighted0(x), add(value(w), mul(c, fee0))))

        def via(c):
            return IF(LE(c, q), up(c))

        def wrap(c, p):
            return intro(LE(c, q), intro_all([(x, limit), (w, ceil)], intros([prefix(c, x), union(c, w)], p)))
        lx = hyp(LT(x, limit))
        z0 = use(inst(zero, x, lx), hyp(prefix(Z, x)))
        init = wrap(Z, derive(weighted0(x), add(value(w), mul(Z, fee0)), P.scale(mul(K, C), same_le(z0)), pa(5, value(w))))
        go = hyp(LE(suc(c), q))
        before = use(hyp(via(c)), weak_lt(lc))

        def advance(ly, hy, ls, hs, lu, hu, lf, hf):
            step = apply(many(next0, (c, lc), (x, lx), (y, ly), (s, ls)), hyp(prefix(suc(c), x)), hy, hs)
            prior = apply(many(before, (y, ly), (u, lu)), hy, hu)
            clean = cut(ls, cut(hs, use(inst(lower0, f, lf), hf)))
            add0 = apply(many(extend, (c, lc), (u, lu), (w, lw), (f, lf)), hu, hyp(union(suc(c), w)), hf)
            return derive(weighted0(x), add(value(w), mul(suc(c), fee0)), P.scale(mul(K, C), same_le(step)), prior, clean, add0, P.scale(cost, weak_lt(lc)))
        raw = get(at(avail, c), y, lambda *xs: get(inst(have, c, lc), s, lambda *ys: get(inst(present, c, D.bounded_succ(weak_lt(lc))), u,
            lambda *us: get(fil(c, at(D.gt, c)), f, lambda *fs: advance(*xs, *ys, *us, *fs)))))
        step = wrap(suc(c), cut(lt_le(at(D.gt, c), go), raw))
        end = use(at(induction(c, via(c), init, step), q), pa(15, q))
        print("union", W.proofs, flush=True)
        lv = hyp(LT(v, cap))

        def final(lx, hx, lu, hu):
            actual = proj(apply(many(aggregate, (v, lv), (x, lx)), hyp(root(total, Z, v)), hx), 0)
            budget = apply(many(end, (x, lx), (u, lu)), hx, hu)
            small0 = use(inst(top, u, lu), hu)
            one = use(pa(7, q), pn)
            tiny = derive(suc(q), square(q), P.scale(q, two), one)
            slack = derive(add(add(square(q), q), O), mul(q, square(q)), tiny, P.scale(square(q), two))
            right0 = D.data(hyp(reach(z, v)))[0]
            raw = derive(scale(mul(q, value(v))), scale(right0), P.scale(mul(K, C), actual), budget,
                       small0, P.scale(K, fee), P.scale(scale(d), slack))
            return cancel_times(pk, raw)
        pr = get(at(avail, q), x, lambda *xs: get(last, u, lambda *us: final(*xs, *us)))
        return intro_all([(v, cap)], intro(root(total, Z, v), give(result(v), z, lz, pair(small, pr))))
    ans = get(threshold, z, work)
    hs = [*frame, whole.f, *supplies(), top.f, drift.f, *comparison_tests(), joint.f]
    return gens(vals, intros(hs, pair(lower, ans)))


if __name__ == '__main__':
    warm0(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
