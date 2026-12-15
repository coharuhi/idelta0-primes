"""Supply the paired laws from the actual partial shears or one flip."""
from signed_move import *
import signed_move as SM
from togglepath import symmetric
from lanes import loc, addr
from xormask import graph
from bitappend import bit


def init(path):
    boot(path)
    global n, u, k, y, l, r, a, b, d, v, s, t, Z, O, move, j, L, cap, fee, lim, z, mask, idx, ry, rz, vals, mid, lower, loss
    global delta, dest, src, slot, w, x0, x1, pc, words, lookup
    n, u, k, y, l, r, a, b, d, v, s, t = vv(3300, 12)
    Z, O = W.Z, W.O
    move, j, L, cap, fee, z, mask, idx, ry, rz = vv(1700, 10)
    vals, mid, lower = vv(1710, 8), vv(1718, 2), vv(1720, 8)
    lim, loss = SM.lim, SM.loss
    delta, dest, src, slot, w, x0, x1 = vv(1740, 7)
    pc = vv(1750, 4)
    words = vv(1754, 2)
    lookup = vv(3055, 4)


def layout(n):
    k, l, i, j = lookup
    return [Ball(k, n, Bex(i, u, AND(Y.dy(i), loc(k, i)))),
             every([(k, n), (i, u), (j, u)], [loc(k, i), loc(k, j)], EQ(i, j)),
             every([(k, n), (l, n), (i, u)], [loc(k, i), loc(l, i)], EQ(k, l))]


def control(i, y):
    p = V(3603)
    return Bex(p, u, AND(loc(addr(i, src), p), bit(p, y)))


def into(i):
    return addr(add(i, delta), dest)


def shift(i, y, z):
    t = V(3583)
    return graph(u, lambda d: Bex(t, i, AND(loc(into(t), d), control(t, y))), y, z)


def support(m, j, y, z, ps):
    return [tag(i % 2, m, j if i < 2 else suc(j), Z, y if i < 2 else z, p) for i, p in enumerate(ps)]


def same(ps):
    return (Signed(*ps[:2]) - Signed(*ps[2:])).zero()


def coherence(shear):
    y, z = words
    if shear:
        params = [(j, L), (y, u), (z, u), (w, u)]
        guards = [shift(j, y, w), shift(suc(j), z, w)]
        entry = support(move, j, y, z, pc)
    else:
        params = [(y, u), (z, u), (idx, u)]
        guards = [loc(slot, idx), change(u, idx, y, z)]
        entry = support(move, Z, y, z, pc)
    return every([*params, *[(p, lim) for p in pc]], [*guards, *entry], same(pc))


def derive_pairs(ly, lz, swap, source, derive, mode):
    bs = [(p, hyp(LT(p, lim))) for p in vals]
    hs = list(map(hyp, slots(move, j, Z, y, z, vals)))
    points = [(y, ly), (z, lz)]

    def combine(case):
        def match(i):
            old = i ^ case
            arr = [2 * old, 2 * old + 1, 4 + 2 * i, 4 + 2 * i + 1]
            return source(i, old, [bs[k] for k in arr], [hs[k] for k in arr], case, points)
        rules = [match(i) for i in [0, 1]]
        aim = budget(vals, Z)
        return derive(*reversed(D.data(hyp(aim))), *map(same_le, rules))
    res = mode(combine)
    return intro_all([(y, u), (z, u), *[(p, lim) for p in vals]], intros([swap.f, *[v.f for v in hs]], res))


def prove():
    dy = hyp(Y.dy(u))
    each, one, different = map(hyp, layout(n))
    common = [dy.f, each.f, one.f, different.f]

    def edit(x, t):
        return EQ(x, mask) if t == Z else R(x, t)
    exists = gen(mask, proj(proj(use(at(expand.copy('xormask', edit), u), dy), 0), 0))
    ly, lz, lk = hyp(LT(y, u)), hyp(LT(z, u)), hyp(LT(k, n))

    def branch(ld, record):
        def pick(lr, sw):
            goal = PN.adjacent(k, y, y, r)
            body = pair(refl(y), give(-W.expr[-goal][2], d, ld, pair(proj(record, 1), sw)))
            return intro_exists(Bex(l, u, Bex(r, u, PN.adjacent(k, y, l, r))), [(y, ly), (r, lr)], body)
        return get(inst(at(exists, d), y, ly), r, pick)
    br = intro_all([(k, n), (y, u)], get(inst(each, k, lk), d, branch))
    print("branches", W.proofs, flush=True)
    universal = reuse.copy('signed_move')
    _, _, derive = setup_normal()

    def compare(length, track):
        src0 = hyp(source(move, length, n, cap, fee))
        result = apply(at(universal, n, u, move, length, cap, fee), dy, br, src0, track)
        return intro(src0.f, result)
    eq = hyp(EQ(twice(add(L, delta)), n))
    lane = list(map(hyp, [LE(dest, O), LE(src, O), -EQ(dest, src)]))
    ready = [rw(flip(eq), lambda m: layout(m)[i], p) for i, p in enumerate((each, one, different))]
    motion = apply(at(reuse.copy('involution'), L, u, delta, dest, src), dy, *lane, *ready)
    total, unique, transition, rest = split(motion, 4)
    lj = hyp(LT(j, L))
    term = hyp(coherence(True))
    swap = hyp(change(u, mask, y, z))
    rev = symmetric(u, mask, y, z, swap)

    def wire(ld, record):
        hit = proj(record, 1)

        def cond(x, y, move):
            return split(apply(many(transition, (j, lj), (mask, ld), x, y), hit, move))
        sym, t1 = cond((y, ly), (z, lz), swap)
        _, t2 = cond((z, lz), (y, ly), rev)

        def select(i, old, args, hs, case, points):
            g = control(j, y if i == 0 else z)
            flag = hyp(control(j, y) if case else -control(j, y))
            if i:
                flag = use(proj(sym, 0), flag) if case else prove_by_contra(g, use(proj(sym, 1), hyp(g)), flag)

            def sameword(lw, sw):
                rules = use(inst([t1, t2][i], w, lw), sw)
                prev = use(proj(rules, 1 - case), flag)
                return apply(many(term, (j, lj), points[old], points[i], (w, lw), *args), prev, sw, *hs)
            return get(inst(at(total, suc(j)), *points[i]), w, sameword)

        def decide(derive0):
            return by_cases(control(j, y), lambda g: derive0(1), lambda g: derive0(0))
        pairlaw = derive_pairs(ly, lz, swap, select, derive, decide)
        return give(Bex(mask, u, ordered(move, j, mask, cap)), mask, ld, pairlaw)
    from lanes import consecutive
    base = H(pa(1, twice(add(L, delta))), consecutive(add(j, delta), add(L, delta), dest, Z, add_lt(lj, delta), lane[0]))
    got = inst(each, into(j), H(eq, base))
    wires = intro_all([(j, L)], get(got, mask, wire))
    print('wires', W.proofs, flush=True)
    shear = intros([eq.f, *[p.f for p in lane], term.f], compare(L, wires))
    single = hyp(coherence(False))
    pos = hyp(LT(slot, n))

    def turn(ld, record):
        def select(i, old, args, hs, case, points):
            return apply(many(single, points[old], points[i], (mask, ld), *args), proj(record, 1), swap if old == 0 else rev, *hs)
        h0 = rw(flip(pa(1, O)), lambda t: LT(j, t), hyp(LT(j, O)))
        h0 = H(pa(3, O, Z), h0)
        eq0 = cases(use(at(D.last, j, Z), h0), absurd(hyp(LT(j, Z)), pa(5, j), EQ(j, Z)), hyp(EQ(j, Z)))
        first = pair_flip(ly, lz, swap, select, derive)
        later = rw(flip(eq0), lambda h: ordered(move, h, mask, cap), first)
        return give(Bex(mask, u, ordered(move, j, mask, cap)), mask, ld, later)
    flips = intro_all([(j, O)], get(inst(each, slot, pos), mask, turn))
    flip_bound = intros([pos.f, single.f], compare(O, flips))
    return gens([n, u, move, cap, fee], intros(common, pack(br, gens([L, delta, dest, src], shear), gen(slot, flip_bound))))


def pair_flip(ly, lz, swap, select, derive):
    bs = [(p, hyp(LT(p, lim))) for p in vals]
    hs = list(map(hyp, slots(move, Z, Z, y, z, vals)))
    pts = [(y, ly), (z, lz)]

    def read(i):
        arr = [2 - 2 * i, 3 - 2 * i, 4 + 2 * i, 5 + 2 * i]
        return select(i, 1 - i, [bs[k] for k in arr], [hs[k] for k in arr], 1, pts)
    res = derive(*reversed(D.data(hyp(budget(vals, Z)))), same_le(read(0)), same_le(read(1)))
    return intro_all([(y, u), (z, u), *[(p, lim) for p in vals]], intros([swap.f, *[v.f for v in hs]], res))


if __name__ == '__main__':
    init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
