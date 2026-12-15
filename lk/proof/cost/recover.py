"""Insert the packed field graph into the arithmetic shared-anchor theorem."""
from locate import guards_of, parts, expand
from field import *
import product as P
import reuse, sys


def build(depth):
    n, q, s = P.n, P.q, P.s
    a = P.Scalar.__new__(P.Scalar)
    P.Array.__init__(a, s, q, P.ps, P.pq)
    for d in range(depth):
        a = P.Square(a, d)
    chart = apply(at(reuse.copy('array' + str(1 << depth)), n, s), P.field0, P.ps, P.side)
    total, single, cover, only = split(chart, 4)

    def replace(x, b):
        if b != W.Z:
            return R(x, b)
        try:
            key, args = parts(x)
        except (ValueError, AssertionError, IndexError):
            return R(x, b)
        return a.hit(*args) if key == 30 else R(x, b)
    frame = [V(451), V(452), V(480), V(500), V(481), V(482)]
    h, D0, mean, bank = map(V, [553, 554, 582, 3700])
    source = expand.copy('locate', replace)
    hyps, pr = guards_of(at(source, *frame, n, a.Y, h, D0, q, mean, bank, a.r))
    assert len(hyps) == 71
    y, j, k = map(V, [555, 650, 651])
    i, x, z = vv(603, 3)
    p, u = vv(630, 2)
    box = [(y, a.Y), (j, n), (k, q)]
    ly, lj, lk = [hyp(LT(t, b)) for t, b in box]
    nej = -EQ(k, j)

    def close0(body):
        return intro_all(box, intro(nej, body))
    li, lx, lz = [hyp(LT(t, b)) for t, b in [(i, a.m), (x, a.r), (z, a.r)]]

    def change(g, t, limit, goal):
        out = Bex(t, limit, goal)
        return get(g, t, lambda l, info: give(out, t, l, info))

    def column(t, lt0, w):
        data = [(y, ly), (t, lt0), (i, li)]
        out = change(many(total, *data), p, a.r, a.hit(y, i, t, p))
        ex = close0(intro_all([(i, a.m)], out))
        eq0 = many(single, *data, (u, hyp(LT(u, a.r))), (w, hyp(LT(w, a.r))))
        same = close0(intro_all([(i, a.m), (u, a.r), (w, a.r)], eq0))
        return ex, same
    fj, uj = column(j, lt_trans(lj, at(D.gt, n)), x)
    fk, uk = column(k, lk, z)
    args = [(y, ly), (j, lj), (k, lk), (x, lx), (z, lz)]
    inputs = [(x, a.r), (z, a.r)]
    find = use(many(cover, *args), hyp(nej))
    pair0 = AND(a.hit(y, p, j, x), a.hit(y, p, k, z))
    inv = close0(intro_all(inputs, change(find, p, a.m, pair0)))
    both = use(many(only, *args, (u, hyp(LT(u, a.m))), (i, li)), hyp(nej))
    unique = close0(intro_all(inputs + [(u, a.m), (i, a.m)], both))
    p1 = proj(P.field0, 0)
    pn = use(at(D.pred, W.Z, n), L(flip(trans(pa(3, W.Z, W.O), pa(1, W.O))), p1))
    pv = L(pa(9, a.r), D.mul_l(a.pr, P.pq))
    proofs = {6: a.pm, 14: pn, 15: pv, 27: P.pq, 41: a.pr,
            52: fj, 53: uj, 54: fk, 55: uk, 56: inv, 57: unique}
    for idx, f in proofs.items():
        assert f.f == hyps[idx], (idx, show(f.f, 7), show(hyps[idx], 7))
        pr = cut(f, pr)
    keep = [P.field0.f, P.ps.f, P.side.f] + [f for idx, f in enumerate(hyps) if idx not in proofs]
    return gens([*frame, n, s, h, D0, mean, bank], intros(keep, pr))


if __name__ == '__main__':
    P.start(sys.argv[1], False)
    W.finish(build(int(sys.argv[2])))
