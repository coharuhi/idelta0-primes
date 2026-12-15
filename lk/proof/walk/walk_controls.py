"""Supply the old identity, one-letter lifting, composition, and determinism requirements."""
from geometry import *
from machine import machine, frame_inputs, radix, up, grow_dy, grow_le
from observe import view
from fingerprints import tracks
from universal_walk import outcome
from review import ap


def explicit_walk(q, b, N, M, P0, w, y, u):
    see = lambda a, x, s: view(rep(q, 3), N, a, x, s)
    step = lambda p, a, w, s, t: machine(q, b, p, a, w, s, t)
    return outcome(rep(q, 16), N, M, P0, w, y, u, see, step)


def prove(program, permutations, lift0):
    h, b, m, N, M = vv(2035, 5)
    q = radix(up(h))
    n, K, W0 = rep(q, 3), rep(q, 16), rep(q, 15)
    fs = frame_inputs(h, b, m)
    hs = [*fs, dy(N), dy(M)]
    dn, dm = map(hyp, hs[-2:])
    table = law(program, h, b, m, *map(hyp, fs))

    def laws(a):
        return split(at(table, a), 5)
    B = num(16)
    a, s = vv(2900, 2)
    unit = intro_all([(a, K), (s, K)], law(laws(a)[0], s, hyp(LT(s, K))))
    all0, once, named = split(law(permutations, M, dm), 3)
    # A chosen one-letter edge must work on every admissible lifted representative.
    l, u, y = vv(2944, 3)
    z, t = vv(2880, 2)
    a, r, v = vv(2796, 3)
    l0, ll, hz, limit, rz = map(hyp, [LT(y, M), LT(l, B), LT(z, N), LE(cube_band(z), N), residue(M, z, u)])
    hit = hyp(action(M, l, y, u))
    dr = hyp(fs[1])
    dq = rw(eq(twice(twice(radix(h))), q), dy, dbl(twice(radix(h)), dbl(radix(h), dr)))
    n0 = grow_dy(Y.products(), dq, 3)
    cap = grow_le(proj(mult(Y.products(), n0, n0), 0), 12)
    supply = law(lift0, K, N, n, M, dn, dm, n0, cap, l, u, y, z, l0, hit, hz, limit, rz)

    def take(lt, cells):
        rem0, probes = split(cells)

        def transfer(lr, lv, data):
            before, edge0, after = split(data, 3)
            prove1 = law(laws(a)[1], l, r, v, ll, lr, lv)
            actual = use(proj(prove1, 0), edge0)
            goal = pack(before, actual, after)
            return intro_exists(Bex(r, K, Bex(v, K, goal.f)), [(r, lr), (v, lv)], goal)
        tests = intro_all([(a, K)], wrap_ex(inst(probes, a, hyp(LT(a, K))), [r, v], transfer))
        body = pair(rem0, tests)
        return give(Bex(t, cube_band(z), body.f), t, lt, body)
    valid = intro_all([(z, N)], intros([limit.f, rz.f], get(supply, t, take)))
    assert valid.f == explicit_walk(q, b, N, M, B, l, y, u)
    works = intro_all([(l, B), (u, M), (y, M)], intro(hit.f, valid))
    p = V(2950)
    a, w, l, s, t, g = vv(2917, 6)
    idx = [(a, K), (w, p), (l, B), (s, K), (t, K), (g, K)]
    _, _, ll, ls, lt, lg = [p for _, p in slots0(idx)]

    def val(p, w, s, t):
        return machine(q, b, p, a, w, s, t)
    start, edge0 = map(hyp, [val(p, w, s, t), val(B, l, t, g)])
    fit = hyp(LE(mul(B, p), W0))
    _, one, step, _, _ = laws(a)
    raw = use(proj(law(one, l, t, g, ll, lt, lg), 1), edge0)
    added = law(step, p, w, s, t, l, g, fit, ls, lt, ll, lg, start, raw)
    comp = intro_all([(p, suc(W0))], intros([LT(W.Z, p), fit.f], intro_all(idx, intros([start.f, edge0.f], added))))
    a, w, s, t, g = vv(2895, 5)
    p = V(2961)
    idx = [(a, K), (w, p), (s, K), (t, K), (g, K)]
    single = law(laws(a)[3], p, w, s, t, g, *[pr for _, pr in slots0(idx)[2:]])
    det = intro_all([(p, suc(W0))], intro(LT(W.Z, p), intro_all(idx, single)))
    return gens([h, b, m, N, M], intros(hs, pack(unit, all0, works, comp, det, once, named)))


if __name__ == '__main__':
    certify(prove)
