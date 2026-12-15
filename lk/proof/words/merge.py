"""Combine closed lists and add a single justified record."""
from records import *
import records as R0


def init_merge(path):
    global h, B, U, m, K, C, Z, O, two, cap, concat
    begin(path)
    h, B, U, m, K, C, Z, O, two, cap = R0.h, R0.B, R0.U, R0.m, R0.K, R0.C, R0.Z, R0.O, R0.two, R0.cap
    concat = apply(at(reuse.copy('words'), h, B, U, m), *map(hyp, T.frame))


def covers(n, w, t, z):
    v = V(1310)
    return Ball(v, B, IF(has(n, w, v), has(t, z, v)))


def merge():
    w, y, z, n, k, d, i, j, v = vv(1320, 6) + [V(1277), V(1330), V(1310)]
    t = add(n, k)
    goal = Bex(d, K, conj(valid(t, d), covers(n, w, t, d), covers(k, y, t, d)))
    lw, ly = hyp(LT(w, K)), hyp(LT(y, K))
    room = hyp(LT(t, cap))
    x0, x1 = hyp(valid(n, w)), hyp(valid(k, y))

    def joint(lz, parts):
        a, b = split(parts)

        def move(side, j, lj, x, lx, rd):
            return use(many(b if side else a, (j, lj), (x, lx)), rd)

        def transport(side, x, p):
            lx, loc = split(p)

            def useat(lj, rd):
                if side:
                    off, lt = add(n, j), D.add_l(n, lj)
                else:
                    off, lt = j, lt_le(lj, D.in_sum(n, k))
                return occurred(t, z, x, lx, off, lt, move(side, j, lj, x, lx, rd))
            return get(loc, j, useat)

        def inclusion(side):
            f = has(k, y, v) if side else has(n, w, v)
            return close([(v, B)], [f], transport(side, v, hyp(f)))

        def carry(side, u, lt):
            def step(lx, data):
                x = V(1331)
                digit, why = split(data)
                moved = move(side, u, lt, x, lx, digit)
                old = hits(k, y) if side else hits(n, w)
                now = transfer(x, old, hits(t, z), lambda a, p: transport(side, a, p), why)
                return give(row(t, z, add(n, u) if side else u), x, lx, pair(moved, now))
            return get(inst(x1 if side else x0, u, lt), V(1331), step)
        it = hyp(LT(i, t))

        def second(le):
            def offset(u, e):
                l = H(refl(t), L(flip(e), it))
                bad = hyp(LE(k, u))
                uk = prove_by_contra(bad.f, l, D.plus_l(n, bad))
                return rw(e, lambda a: row(t, z, a), carry(True, u, uk))
            import smooth as S
            return S.gap_le(n, i, V(1332), le, offset)
        good = gen(i, intro(it.f, by_cases(LT(i, n), lambda lt: carry(False, i, lt), second)))
        return give(goal, z, lz, pack(good, inclusion(False), inclusion(True)))
    import smooth as S
    S.Z, S.O = Z, O
    joined = use(at(many(concat, (w, lw), (y, ly)), n, k), room)
    return close([(w, K), (y, K)], [], gens([n, k], intros(
                 [x0.f, x1.f, room.f], get(joined, z, joint))))


def append():
    w, v, n, y, x, j, i = vv(1340, 6) + [V(1277)]
    old = hyp(valid(n, w))
    why = hyp(reason(v, hits(n, w)))
    nh = hyp(LT(n, h))
    lw, lv = hyp(LT(w, K)), hyp(LT(v, B))

    def write(ly, info):
        new, prefix = split(info)

        def tr(a, p):
            la, loc = split(p)

            def old_at(lj, d):
                r = T.keep(prefix, j, lj, a, la, d)
                return occurred(suc(n), y, a, la, j, lt_trans(lj, at(D.gt, n)), r)
            return get(loc, j, old_at)

        def copy(lx, data):
            d, f = split(data)
            e = T.keep(prefix, i, hyp(LT(i, n)), x, lx, d)
            g = transfer(x, hits(n, w), hits(suc(n), y), tr, f)
            return give(row(suc(n), y, i), x, lx, pair(e, g))
        yes = get(inst(old, i, hyp(LT(i, n))), x, copy)
        latest = transfer(v, hits(n, w), hits(suc(n), y), tr, why)
        top = give(row(suc(n), y, n), v, lv, pair(new, latest))
        tail = rw(flip(hyp(EQ(i, n))), lambda t: row(suc(n), y, t), top)
        li = hyp(LT(i, suc(n)))
        valid_ = gen(i, intro(li.f, cases(use(at(D.last, i, n), li), yes, tail)))
        hit = occurred(suc(n), y, v, lv, n, at(D.gt, n), new)
        return proof(v, suc(n), suc(n), at(D.gt, suc(n)), y, ly, valid_, hit)
    result = get(T.store(w, lw, n, nh, v, lv), y, write)
    return close([(w, K), (n, h), (v, B)], [old.f, why.f], result)


def prove():
    return finish_frame(pack(opened(), merge(), append()))


if __name__ == '__main__':
    init_merge(sys.argv[1])
    W.finish(prove())
