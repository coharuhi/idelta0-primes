"""Populate a schedule of field sizes without supplying any operation facts."""
from path import *
import path as S
import smooth as M


def load_schedule(path, src=None):
    global h, B, U, m, K, C, Z, O, two, cap, full, wide, empty, cb
    if src:
        S.load_path(path, src)
    else:
        R0.begin(path)
        S.h, S.B, S.U, S.m, S.K, S.C, S.Z, S.O = R0.h, R0.B, R0.U, R0.m, R0.K, R0.C, R0.Z, R0.O
        S.two, S.cap = R0.two, R0.cap
    h, B, U, m, K, C, Z, O, two, cap = R0.h, R0.B, R0.U, R0.m, R0.K, R0.C, R0.Z, R0.O, R0.two, R0.cap
    if src:
        full = S.full
    wide = {two: R0.small}
    empty = T.empty
    M.Z, M.O = Z, O
    cb = pa(15, C)
    for i in range(1, 5):
        cb = le_le(cb, D.factor(R0.pos, power(i)))
    cb = le_le(cb, R0.space)


def target(i, w):
    return Bex(V(1604), C, level_at(w, i, V(1604)))


def unit(w, i, x, read_, why):
    return give(target(i, w), x, wide[two], pair(read_, why))


def seed():
    w = V(1650)

    def got(lw, info):
        rd, _ = split(info)
        i = V(1603)
        lt = hyp(LT(i, O))
        eq = D.anti(M.hyp_le_zero(i, lt), pa(5, i))
        at_i = rw(flip(eq), lambda t: T.read(w, t, two), rd)
        val = choose_or([EQ(two, two), prior_level(w, i, two)], 0, refl(two))
        plan = intro_all([(i, O)], unit(w, i, two, at_i, val))
        return present(two, O, wide[two], O, at(D.gt, O), w, lw, plan, Z, pa(6), rd)
    pos = lt_le(wide[two], cb)
    return get(T.store(Z, empty, Z, R0.top, two, pos), w, got)


def lift_reach():
    s, b, d, n, w, i = vv(1651, 6)
    src = hyp(reaches(s, b))
    le = hyp(LE(b, d))

    def found(ln, lw, info):
        plan, data = split(info)

        def witness(li, rd):
            return present(s, d, proj(src, 0), n, lt_le(ln, D.add_r(le, O)), w, lw, plan, i, li, rd)
        return get(data, i, witness)
    return gens([s, b, d], intros([src.f, le.f], wrap_ex(proj(src, 1), [n, w], found)))


def copy_plan(n, w, d, plan, keep_):
    i, r = V(1603), V(1659)
    before = hyp(LT(i, n))

    def move(lr, old):
        digit, why = split(old)
        new = T.keep(keep_, i, before, r, lt_le(lr, cb), digit)
        j, s, c = vv(1660, 3)

        def step(lj, ls, lc, info):
            big, e, f, g, rd = split(info, 5)
            after = T.keep(keep_, j, lt_trans(lj, before), s, lt_le(lt_trans(ls, lr), cb), rd)
            return intro_exists(prior_level(d, i, r), [(j, lj), (s, ls), (c, lc)], pack(big, e, f, g, after))
        fs = [EQ(r, two), prior_level(d, i, r)]
        reason = either(why, lambda k, p: choose_or(fs, k, p if not k else wrap_ex(p, [j, s, c], step)))
        return give(target(i, d), r, lr, pair(new, reason))
    return get(inst(plan, i, before), r, move)


def extended(n, w, d, plan, keep_, tail):
    i = V(1603)
    li = hyp(LT(i, suc(n)))
    old = copy_plan(n, w, d, plan, keep_)
    latest = rw(flip(hyp(EQ(i, n))), lambda t: target(t, d), tail)
    return intro_all([(i, suc(n))], cases(use(at(D.last, i, n), li), old, latest))


def pad(r, sc, n0, w0, j, lw0, plan0, lj, rd0, i, top, width):
    # Pad the original plan with twos, retaining the level at position j.
    u, w, y = vv(1680, 3)

    def anchored(k):
        a = V(1683)
        return Bex(a, K, AND(describes(k, a), T.read(a, j, r)))

    def claim(k):
        return chain(LT(k, cap), LE(n0, k), anchored(k))

    def sub(k, ans):
        return intros([LT(k, cap), LE(n0, k)], ans)

    def same(k, e):
        p = rw(e, lambda x: describes(x, w0), plan0)
        return give(anchored(k), w0, lw0, pair(p, rd0))
    base = sub(Z, absurd(lt_le(lj, hyp(LE(n0, Z))), pa(5, j), anchored(Z)))
    ih = use(at(D.pred, u, h), hyp(LT(suc(u), cap)))

    def less(lt):
        le = D.from_succ(n0, u, lt)
        old = apply(hyp(claim(u)), lt_trans(ih, at(D.gt, h)), le)

        def before(lw, body):
            plan, rd = split(body)

            def fill(ly, data):
                now, keep_ = split(data)
                why = choose_or([EQ(two, two), prior_level(y, u, two)], 0, refl(two))
                last_ = unit(y, u, two, now, why)
                fresh = extended(u, w, y, plan, keep_, last_)
                digit = T.keep(keep_, j, lt_le(lj, le), r, lt_le(sc, cb), rd)
                return give(anchored(suc(u)), y, ly, pair(fresh, digit))
            return get(T.store(w, lw, u, ih, two, lt_le(wide[two], cb)), y, fill)
        return get(old, w, before)
    step = sub(suc(u), D.with_le(hyp(LE(n0, suc(u))), less, lambda e: same(suc(u), e)))
    return apply(at(induction(u, claim(u), base, step), i), top, width)


def grow_schedule():
    r, b, c, w, y, j, n0, w0 = vv(1670, 8)
    big, sqC, half, room, lower = map(hyp, [LT(O, r), LT(sq(r), C), EQ(twice(c), r), LT(cost(b), h), reaches(r, b)])
    n = cost(b)
    bn = pa(15, b)
    for k in range(1, 8):
        bn = le_le(bn, D.in_sum(A0.cost(b, k), b))
    sc, src = split(lower)

    def found(ln0, lw0, body):
        plan0, entry = split(body)
        nb = D.from_succ(n0, b, ln0)
        nn = le_le(nb, bn)

        def earlier(lj, rd):
            combined = pad(r, sc, n0, w0, j, lw0, plan0, lj, rd, n, lt_trans(room, at(D.gt, h)), nn)

            def before(lw, data):
                plan, held = split(data)

                def finish(ly, info):
                    now, keep_ = split(info)
                    jn = lt_le(lj, nn)
                    tr = T.keep(keep_, j, jn, r, lt_le(sc, cb), held)
                    one = D.discard(j, b, lt_le(lj, nb))
                    cost_ = one
                    for _ in range(7):
                        cost_ = plus_bounds(cost_, one)
                    lt = sq_big(r, big)[0]
                    earlier = intro_exists(prior_level(y, n, sq(r)), [(j, jn), (r, lt), guard(c, r)],
                                     pack(big, refl(sq(r)), half, cost_, tr))
                    why = choose_or([EQ(sq(r), two), prior_level(y, n, sq(r))], 1, earlier)
                    last_ = give(target(n, y), sq(r), sqC, pair(now, why))
                    fresh = extended(n, w, y, plan, keep_, last_)
                    return present(sq(r), up(b), sqC, suc(n), at(D.gt, suc(n)), y, ly, fresh, n, at(D.gt, n), now)
                return get(T.store(w, lw, n, room, sq(r), lt_le(sqC, cb)), y, finish)
            return get(combined, w, before)
        return get(entry, j, earlier)
    return gens([r, b], intro_all([(c, r)], intros([p.f for p in (big, sqC, half, room, lower)],
                                                        wrap_ex(src, [n0, w0], found))))


def prove():
    return finish_frame(pack(seed(), lift_reach(), grow_schedule()))


if __name__ == '__main__':
    load_schedule(sys.argv[1])
    W.finish(prove())
