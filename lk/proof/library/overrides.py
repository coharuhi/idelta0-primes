"""Supply the two changed suffixes once for all choices of seed and short input."""
from branches import *
import branches as B0


def init3(path):
    B0.init2(path)
    global h, B, U, m, K, Z, O, M, N, J, Q, n, w, s, cur, params, limit, context, u
    h, B, U, m, K, Z, O = A.h, A.B, A.U, A.m, A.K, W.Z, W.O
    M, N, J, Q = C.params
    n, w, s, cur = C0.n, C0.w, C0.s, C0.cur
    params = C0.params
    limit = C0.limit
    context = B0.context
    u = B0.u


def output_guards():
    i, j, r = vv(3080, 3)
    return [Y.dy(u), Ball(i, n, Bex(r, u, AND(Y.dy(r), outslot(i, r)))),
            Ball(i, n, Ball(j, n, Ball(r, u, chain(outslot(i, r), outslot(j, r), EQ(i, j)))))]


def prove():
    z, P0, x, p = vv(3031, 4)
    y, y0, y1, i = vv(3071, 4)
    r, j = vv(3084, 2)
    src = at(reuse.copy('branches'), *params, z, P0, x, p, u, y, y0, y1, *context)
    hs, claims = open0(src, 21)
    du, total, one = map(hyp, output_guards())
    li = hyp(LT(i, n))

    def edits(v, flag):
        def new(k):
            return AND(IF(EQ(k, cur), flag), IF(LT(cur, k), suffix(y, k)))

        def patch(a, b):
            return code(new, a) if b == Z else R(a, b)
        return proj(use(at(expand.copy('cube', patch), u), du), 0)

    def holds(f, flag, g):
        def new(k):
            return AND(IF(EQ(k, cur), flag), IF(LT(cur, k), suffix(y, k)))

        def show(lr, data):
            pos, slot0, on = split(data, 3)
            row = use(inst(g, r, lr), pos)

            def found(lj, info):
                eq = apply(many(one, (j, lj), (i, li), (r, lr)), proj(info, 0), slot0)
                return move(eq, new, proj(info, 1))
            return get(use(proj(row, 0), on), j, found)

        def take(lr, data):
            pos, slot0 = split(data)
            row = use(inst(g, r, lr), pos)
            hit = give(code(new, r), i, li, pair(slot0, hyp(new(i))))
            return give(suffix(f, i), r, lr, pack(pos, slot0, use(proj(row, 1), hit)))
        change = equiv(suffix(f, i), new(i), get(hyp(suffix(f, i)), r, show), get(inst(total, i, li), r, take))
        eq, lt = hyp(EQ(i, cur)), hyp(LT(cur, i))
        a = combine_iff(change, reduce1(new(i), 0, eq, {1: same_le(eq)}))
        b = combine_iff(change, reduce1(new(i), 1, lt, {0: neflip(neq(lt))}))
        return intro_all([(i, n)], pair(intro(eq.f, a), intro(lt.f, b)))
    f0, f1 = EQ(Z, O), EQ(O, O)
    a0 = edits(y0, f0)
    a1 = edits(y1, f1)

    def ready(lt, gg, lr, ff):
        match = gens([z, P0, x, p], intros(hs[15:18], cut(holds(y0, f0, gg), cut(holds(y1, f1, ff), claims))))
        result = Bex(y0, u, Bex(y1, u, match.f))
        return intro_exists(result, [(y0, lt), (y1, lr)], match)
    answer = get(a0, y0, lambda lt, gg: get(a1, y1, lambda lr, ff: ready(lt, gg, lr, ff)))
    return gens([*params, u, y, *context], intros([*hs[:15], hs[18], *output_guards()], answer))


if __name__ == '__main__':
    init3(sys.argv[1])
    W.finish(prove())
