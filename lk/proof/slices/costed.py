"""One common address space for both tables from the ordinary fitted width."""
from storeword import *
import storeword as C0, tight


def prove_cost():
    h, B, U, m = C0.h, C0.B, C0.U, C0.m
    a0, t, x = C0.a0, C0.t, C0.x
    H0, addr, L0, w = C0.height, C0.addr, C0.L0, C0.w
    b, pred = C0.rad, C0.pred
    p, n = vv(2730, 2)
    q = suc(p)
    *frame, fit, top, room = map(hyp, C0.assume)
    hs = [LT(W.O, q), Y.dy(q), LE(up(x, 10), q), LE(q, up(x, 11))]
    pq, dy, lower, upper = map(hyp, hs)
    pt = proj(proj(fit, 0), 0)
    px = twice_pos(pt)
    ph = lt_le(px, room)
    xq = le_le(climb(px, 10), lower)
    hq = le_le(upper, powerbound(room, 11))
    tight.C.m = up(q, 6)
    params, extended, req = tight.space(h, q, [B, U, m])
    _, base, _, _, max0, r = params
    ready = [proj(extended[0], 1), proj(extended[1], 0), proj(extended[2], 1), proj(extended[3], 0)]
    evidence = [cut(hq, cut(ph, pr)) for pr in ready]
    distant = apply(at(reuse.copy('storeword'), h, base, max0, r, a0, t), *evidence, fit, top, room)
    theorem = at(reuse.copy('twotables'), *A.pars, x, p, n)

    def take(lm, lh, la, ll, lw, summary):
        data = split(summary, 17)
        cover, paid, ratio, rank, rate, minimum = data[11:]
        bound = hyp(LE(twice(n), mul(L0, H0)))
        pos = hyp(LT(W.Z, n))
        el = D.from_succ(L0, t, ll)
        height = D.from_succ(H0, t, lh)
        width = le_le(prod_bound(el, height), prod_bound(D.in_sum(t, t), D.in_sum(t, t)))
        aq = le_le(le_le(D.in_sum(n, n), bound), le_le(width, le_le(climb(span.pos2(px), 9), lower)))
        both = apply(theorem, *frame, minimum, room, pq, dy, upper, xq, pos, aq)
        coarse = [H0, b, addr, pred, w, L0, t]

        def transform(available, br):
            labels, proof = split(available)

            def takeword(lv, lu, all0):
                budget, layout, out = split(all0, 3)
                current = V(2640)
                table = apply(at(out, *coarse, current), *data[:11], br)
                payload = pack(budget, layout, gen(current, table))
                parts = [(D.data(v)[0], D.data(v)[1]) for v in (lv, lu)]
                a, c = parts
                return intro_exists(Bex(*a, Bex(*c, payload.f)), [(a[0], lv), (c[0], lu)], payload)
            return pair(labels, wrap_ex(proof, vv(2182, 2), takeword))
        y, J = vv(2412, 2)

        def inside(ly, lj, choices):
            *rest, found = split(choices, 6)

            def placed(lcode, record):
                tr, left0, right0 = split(record, 3)
                content = pack(tr, transform(left0, cover), transform(right0, bound))
                return give(Bex(V(2310), mul(base, max0), content.f), V(2310), lcode, content)
            result = pack(*rest, get(found, V(2310), placed))
            return intro_exists(Bex(y, suc(x), Bex(J, suc(x), result.f)), [(y, ly), (J, lj)], result)
        real = gen(n, intros([pos.f, bound.f], wrap_ex(both, [y, J], inside)))
        value = pair(summary, real)
        target = value.f
        names = [pred, H0, addr, L0, w]
        bounds = [lm, lh, la, ll, lw]
        for v, l in reversed(list(zip(names, bounds))):
            target = Bex(v, D.data(l)[1], target)
        return intro_exists(target, list(zip(names, bounds)), value)
    result = wrap_ex(distant, [pred, H0, addr, L0, w], take)
    return gens([*C0.pars, p], intros([*C0.assume, *hs], result))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove_cost())
