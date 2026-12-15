"""Project a unique signed pair at each point, preserving the cancelling masks."""
from product_grid import *
import product_grid as PG
from advance import or1, or2


def init_cols(path):
    init_product(path)
    global j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full, cell, comp, unit, I, J, n, u, k, y, l, r, a, b, d, e, err, mask, inner, D0, V0, V1, top, Q, left0, right0, p, s, cap, A0, A1, Y0, Y1
    j, x, v, w, Z, O, fr, h, B, U, m, args, room, q, c, small, full = C.j, C.x, C.v, C.w, C.Z, C.O, C.fr, C.h, C.B, C.U, C.m, C.args, C.room, C.q, C.c, C.small, C.full
    comp, unit, cell, Q, top, n, u, k, y, l, r, a, b, d, e = PG.comp, PG.unit, PG.cell, PG.Q, PG.top, PG.n, PG.u, PG.k, PG.y, PG.l, PG.r, PG.a, PG.b, PG.d, PG.e
    I, J, p, s, a, b = vv(892, 6)
    mask = V(820)
    cap = suc(comp)
    A0, A1, Y0, Y1 = vv(900, 4)


def couple(i, y, p, s):
    return R(sums.address(53, [i, y, p]), s)


def projection(side, y, i, p):
    t = V(898)
    return Bex(t, cap, couple(i, y, t, p) if side else couple(i, y, p, t))


def joined(i, y, p, s):
    return AND(projection(0, y, i, p), projection(1, y, i, s))


def standard(pair0=couple):
    total = every([(I, q), (y, u)], [], Bex(p, cap, Bex(s, cap, pair0(I, y, p, s))))
    one = every([(I, q), (y, u), *bounds([p, s, a, b], cap)], [pair0(I, y, p, s), pair0(I, y, a, b)], AND(EQ(p, a), EQ(s, b)))
    return [total, one]


def path(i, odd, f=couple):
    z, t, p, s = vv(825, 4)
    bs = [(z, u), (t, u), (p, cap), (s, cap)]
    return every(bs, [change(u, mask, z, t), f(i, z, p, s)], f(i, t, s, p) if odd else f(i, t, p, s))


def sign(i, j, f=couple):
    return OR(AND(path(i, True, f), path(j, False, f)), AND(path(i, False, f), path(j, True, f)))


def needed(f=couple):
    i, j = V(838), V(3822)
    return every([(i, q), (j, q)], [-EQ(j, i)], Bex(mask, u, sign(i, j, f)))


def prove():
    all0, one, different = map(hyp, [*standard(), needed()])
    fresh = list(zip(vv(905, 6), [q, u, cap, cap, cap, cap]))
    unique = intro_all(fresh, many(one, *[(i, hyp(LT(i, b))) for i, b in fresh]))
    li, ly, lp, ls = map(hyp, [LT(I, q), LT(y, u), LT(p, cap), LT(s, cap)])

    def pack0(i, y, p, s, lp, ls, g):
        return pair(give(projection(0, y, i, p), s, ls, g), give(projection(1, y, i, s), p, lp, g))
    pair0 = hyp(couple(I, y, p, s))
    row = hyp(joined(I, y, p, s))

    def combine0(la, g):
        def right(lb, h):
            eq = proj(apply(many(unique, (I, li), (y, ly), (p, lp), (a, la), (b, lb), (s, ls)), g, h), 1)
            return rw(eq, lambda t: couple(I, y, p, t), g)
        return get(proj(row, 1), b, right)
    back = get(proj(row, 0), a, combine0)
    equiv0 = intro_all([(I, q), (y, u), (p, cap), (s, cap)], pair(intro(pair0.f, pack0(I, y, p, s, lp, ls, pair0)), intro(row.f, back)))

    def single(side):
        lj = hyp(LT(j, q))

        def ready(lp, ls, g):
            v0, l = [(p, lp), (s, ls)][side]
            return give(Bex(x, cap, projection(side, y, j, x)), v0, l, proj(pack0(j, y, p, s, lp, ls, g), side))
        total = intro_all([(y, u), (j, q)], wrap_ex(many(all0, (j, lj), (y, ly)), [p, s], ready))
        preds = [projection(side, y, j, r) for r in [v, w]]
        lv, lw = hyp(LT(v, cap)), hyp(LT(w, cap))

        def choose(lp, g):
            def next0(ls, h):
                args = [(v, lv), (p, lp), (w, lw), (s, ls)] if not side else [(p, lp), (v, lv), (s, ls), (w, lw)]
                return proj(apply(many(unique, (j, lj), (y, ly), *args), g, h), side)
            return get(hyp(preds[1]), s, next0)
        same = intro_all([(y, u), (j, q), (v, cap), (w, cap)], intros(preds, get(hyp(preds[0]), p, choose)))
        return [total, same]
    i, l = V(838), V(3822)
    li, lj, neq = hyp(LT(i, q)), hyp(LT(l, q)), hyp(-EQ(l, i))

    def witness(lm, law):
        z, t, k, r = vv(825, 4)
        lz, lt, lk, lr = map(hyp, [LT(z, u), LT(t, u), LT(k, cap), LT(r, cap)])

        def transfer(i, lv, pr, odd):
            hit = hyp(change(u, mask, z, t))
            data = hyp(joined(i, z, k, r))
            raw = use(proj(many(equiv0, (i, lv), (z, lz), (k, lk), (r, lr)), 1), data)
            pos = apply(many(pr, (z, lz), (t, lt), (k, lk), (r, lr)), hit, raw)
            new = pack0(i, t, r, k, lr, lk, pos) if odd else pack0(i, t, k, r, lk, lr, pos)
            return intro_all([(z, u), (t, u), (k, cap), (r, cap)], intros([hit.f, data.f], new))
        goal = sign(i, l, joined)

        def select(which):
            left, right = split(hyp(W.expr[law.f][which + 1]))
            data = pair(transfer(i, li, left, not which), transfer(l, lj, right, which))
            return or1(data, W.expr[goal][2]) if not which else or2(W.expr[goal][1], data)
        return give(Bex(mask, u, goal), mask, lm, cases(law, select(0), select(1)))
    raw = use(many(different, (i, li), (l, lj)), neq)
    result = intro_all([(i, q), (l, q)], intro(neq.f, get(raw, mask, witness)))
    assert result.f == needed(joined)
    return gens([q, u, comp], intros([all0.f, one.f, different.f], pack(equiv0, *single(0), *single(1), result)))


if __name__ == '__main__':
    init_cols(sys.argv[1])
    W.finish(prove())
