"""Simultaneous controlled toggles, using one formula for every intermediate word."""
from togglepath import *
import togglepath as TP


def begin(path):
    init(path)
    global n, u, V0, B, e, k, l, d, y, z, a, b, c, r, p, t, i, j, Z, O, h, g, v
    n, u, V0, B, e, k, l, d, y, z, a, b, c, r, p, t, i, j = vv(3550, 18)
    Z, O = W.Z, W.O
    h, g, v = vv(3580, 3)


def slot(i, d):
    return R(sums.address(34, [i]), d)


def mask(k, y, d):
    t = V(3583)
    return Bex(t, k, AND(slot(t, d), gate(t, y)))


def shift(k, y, z):
    return graph(u, lambda j: mask(k, y, j), y, z)


def schedule():
    use0 = Ball(i, n, Bex(d, u, AND(Y.dy(d), slot(i, d))))
    unique = every([(i, n), (d, u), (h, u)], [slot(i, d), slot(i, h)], EQ(h, d))
    apart = every([(i, n), (j, n), (d, u)], [slot(i, d), slot(j, d)], EQ(j, i))
    stable = every([(i, n), (d, u), (y, u), (z, u), (j, n)], [slot(i, d), change(u, d, y, z)], iff(gate(j, y), gate(j, z)))
    return [use0, unique, apart, stable]


def stable_mask(stable, li, ld, ly, lz, selected, swap, point):
    t = V(3583)

    def side(reverse):
        s, t0 = (z, y) if reverse else (y, z)

        def one(lt, data):
            hit, truth = split(data)
            same = apply(many(stable, (i, li), (d, ld), (y, ly), (z, lz), (t, lt_trans(lt, li))), selected, swap)
            pair0 = pair(hit, use(proj(same, int(reverse)), truth))
            return give(mask(i, t0, point), t, lt, pair0)
        return get(hyp(mask(i, s, point)), t, one)
    return equiv(mask(i, y, point), mask(i, z, point), side(False), side(True))


def edits0(li, ld, selected, point, lp, unique, different):
    t = V(3583)
    flag = AND(EQ(point, d), gate(i, y))
    earlier = mask(i, y, point)
    later = mask(suc(i), y, point)

    def past(lt, hits):
        hit, yes = split(hits)
        less = hyp(LT(t, i))
        same = hyp(EQ(t, i))
        got = give(earlier, t, less, hits)
        moved = rw(same, lambda a: AND(slot(a, point), gate(a, y)), hits)
        force = apply(many(unique, (i, li), (d, ld), (point, lp)), selected, proj(moved, 0))
        body = pair(force, proj(moved, 1))
        return cases(use(at(D.last, t, i), lt), either(got, flag, False),
                     prove_by_contra(-OR(earlier, flag), body, proj(hyp(-OR(earlier, flag)), 1)))
    forward = get(hyp(later), t, past)

    def insert(lt, hits):
        return give(later, t, lt_trans(lt, at(D.gt, i)), hits)
    case1 = get(hyp(earlier), t, insert)
    eq, yes = split(hyp(flag))
    case2 = give(later, i, at(D.gt, i), pair(rw(flip(eq), lambda p: slot(i, p), selected), yes))
    reverse = cases(hyp(OR(earlier, flag)), case1, case2)
    same = equiv(later, OR(earlier, flag), forward, reverse)

    def fail(lt, hits):
        h0 = rw(hyp(EQ(point, d)), lambda p: slot(t, p), proj(hits, 0))
        clash = apply(many(different, (i, li), (t, lt_trans(lt, li)), (d, ld)), selected, h0)
        return prove_by_contra(EQ(point, d), clash, neq(lt))
    return same, intro(earlier, get(hyp(earlier), t, fail))


def prove():
    dy0 = hyp(Y.dy(u))
    _, one, different, stable = map(hyp, schedule())

    def place(a, b):
        return mask(k, y, a) if b == Z else R(a, b)
    ok, unq = split(proj(use(at(expand.copy('xormask', place), u), dy0), 0))
    ly, lz, lv = [hyp(LT(x, u)) for x in (y, z, v)]
    first = intro_all([(y, u)], inst(ok, y, ly))
    unique = intro_all([(y, u), (z, u), (v, u)], many(unq, (y, ly), (z, lz), (v, lv)))
    li, ld = hyp(LT(i, n)), hyp(LT(d, u))
    selected, swap = hyp(slot(i, d)), hyp(change(u, d, y, z))
    same = apply(many(stable, (i, li), (d, ld), (y, ly), (z, lz), (i, li)), selected, swap)
    j = V(2450)
    lj, dj = hyp(LT(j, u)), hyp(Y.dy(j))
    old = hyp(shift(suc(i), y, v))
    switch = use(inst(swap, j, lj), dj)
    new = use(inst(old, j, lj), dj)
    s0, s1 = edits0(li, ld, selected, j, lj, one, different)
    same0 = stable_mask(stable, li, ld, ly, lz, selected, swap, j)

    def next0(on):
        point = z if on else y
        flag = hyp(gate(i, y) if on else -gate(i, y))
        # Isolate the control bit and reuse the XOR identity at each slot.
        m0, m1, m2 = mask(i, y, j), mask(suc(i), y, j), mask(i, z, j)
        e0 = EQ(j, d)
        part = iff(m1, xor(m0, e0)) if on else iff(m1, m0)
        edit = boole(part, [m0, m1, e0, gate(i, y)], s0, s1, flag)
        outcome = iff(bit(j, v), xor(bit(j, point), m0))
        if on:
            moved = boole(outcome, [bit(j, v), bit(j, y), bit(j, z), m1, m0, e0], edit, new, switch)
            last = boole(iff(bit(j, v), xor(bit(j, z), m2)), [bit(j, v), bit(j, z), m0, m2], moved, same0)
        else:
            last = boole(outcome, [bit(j, v), bit(j, y), m1, m0], edit, new)
        return intro(flag.f, intro_all([(j, u)], intro(dj.f, last)))
    child = intro(old.f, pair(next0(True), next0(False)))
    link = intro_all([(i, n), (d, u), (y, u), (z, u)], intros([selected.f, swap.f], pair(same, intro_all([(v, u)], child))))
    return gens([n, u], intros([dy0.f, *schedule()], pack(gen(k, first), gen(k, unique), link)))


if __name__ == '__main__':
    begin(sys.argv[1])
    W.finish(prove())
