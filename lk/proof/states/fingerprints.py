"""Reconstruct a single large state from separating probes with small deterministic transitions."""
from probe_run import *


def agrees(K, x, y, see=probe):
    a, u = vv(2796, 2)
    return Ball(a, K, Bex(u, K, AND(see(a, x, u), see(a, y, u))))


def tracks(K, x, l, y, see=probe, advance=transition):
    a, u, v = vv(2796, 3)
    return Ball(a, K, Bex(u, K, Bex(v, K, conj(see(a, x, u), advance(a, l, u, v), see(a, y, v)))))


def reconstruct(K, J, L, j, h, x, z, G=place, see=probe, advance=transition):
    a, u = vv(2796, 2)
    return Ball(a, K, Bex(u, K, AND(see(a, z, u), run0(K, J, L, a, j, h, x, u, G, see, advance))))


def separates(K, N, see=probe):
    a, x, y, u = vv(2799, 4)
    return [every([(a, K), (x, N)], [], Bex(u, K, see(a, x, u))),
            every([(x, N), (y, N)], [agrees(K, x, y, see)], EQ(x, y))]


def prove():
    K, J, L, N, x, j, h, z, y, l, a, u, v, t = vv(2803, 14)
    Z, O = W.Z, W.O
    a = V(2796)
    hs = [*laws0(K, J, L), *laws1(K, N), *separates(K, N)]
    *ground, total, dist = map(hyp, hs)
    observe = ground[-2]
    allruns = apply(at(reuse.copy('probe_run'), K, J, L, N), *ground)
    la, lx = map(hyp, [LT(a, K), LT(x, N)])
    initial, single, step = split(many(allruns, (a, la), (x, lx)), 3)

    def matched(j, h, z):
        return reconstruct(K, J, L, j, h, x, z)

    def all_probes(goal, proof):
        op, i, k = W.expr[-goal]
        assert op == 'E'
        return intro_all([(a, K)], proof(W.sub(W.expr[-k][2], i, a)))

    def start(goal):
        def seed(lu, info):
            return give(goal, u, lu, pair(info, use(inst(initial, u, lu), info)))
        return get(many(total, (a, la), (x, lx)), u, seed)
    begin = all_probes(matched(J, Z, x), start)
    args = [(j, suc(J)), (h, L), (z, N), (y, N)]
    lj, lh, lz, ly = [v for _, v in slots0(args)]
    first, second = hyp(matched(j, h, z)), hyp(matched(j, h, y))

    def compare(goal):
        def same0(lu, one, lv, two):
            ox, rx = split(one)
            oy, ry = split(two)
            e = apply(many(single, (j, lj), (h, lh), (u, lu), (v, lv)), rx, ry)
            return give(goal, u, lu, pair(ox, rw(flip(e), lambda s: probe(a, y, s), oy)))
        return get(inst(first, a, la), u, lambda *ar: get(inst(second, a, la), v, lambda *bs: same0(*ar, *bs)))
    common = all_probes(agrees(K, z, y), compare)
    uniq = intro_all(args, intros([first.f, second.f], use(many(dist, (z, lz), (y, ly)), common)))
    tail = [(j, J), (h, L), (z, N), (l, K), (y, N)]
    lj, lh, lz, ll, ly = [v for _, v in slots0(tail)]
    old = hyp(matched(suc(j), h, z))
    drift = hyp(tracks(K, z, l, y))

    def next0(goal):
        def advance(lt, before, lu, lv, info):
            view, state = split(before)
            src, move, out = split(info, 3)
            e = apply(many(observe, (a, la), (z, lz), (t, lt), (u, lu)), view, src)
            same0 = rw(e, lambda s: run0(K, J, L, a, suc(j), h, x, s), state)
            after = apply(many(step, (j, lj), (h, lh), (l, ll), (u, lu), (v, lv)), same0, move)
            return give(goal, v, lv, pair(out, after))
        return get(inst(old, a, la), t, lambda *ar: wrap_ex(inst(drift, a, la), [u, v], lambda *bs: advance(*ar, *bs)))
    new = all_probes(matched(j, ap(K, h, l), y), next0)
    forward = intro_all(tail, intros([old.f, drift.f], new))
    return gens([K, J, L, N], intros(hs, intro_all([(x, N)], pack(begin, uniq, forward))))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
