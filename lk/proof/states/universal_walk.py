"""Read the walk by testing every representative of the low word. Only polynomially bounded lifts occur."""
from lifted_word import *


def stage0(P, a, w, s, t):
    return literal(216, [P, a, w, s], t)


def outcome(K, N, M, P, w, y, u, V=probe, D0=stage0):
    z, t = vv(2880, 2)
    d = mul(square(P), suc(z))
    update = lambda a, l, s, r: D0(P, a, l, s, r)
    return every([(z, N)], [LE(d, N), residue(M, z, u)], Bex(t, d, AND(residue(M, t, y), tracks(K, z, w, t, V, update))))


def prove():
    q, m, Q, J, C = vv(2882, 5)
    j, Y, z, w, u, y, t = vv(2829, 7)
    K, B = rep(q, 16), rep(q, 15)
    N = lift_size(Q, C)
    M = mul(C, Y)

    def step(a, l, s, r):
        return stage0(B, a, l, s, r)

    def E(j, Y, w, P, y, u):
        return outcome(K, N, mul(C, Y), P, w, y, u)
    idx = [(j, J), (Y, suc(Q)), (z, N), (w, B), (u, M), (y, M)]
    flags = [rank(q, m, j, Y), LE(mul(q, Y), Q), budget(N, mul(q, Y), z), residue(M, z, u), E(j, Y, w, B, y, u)]
    ry, fit, bound, rem0, reading = map(hyp, flags)
    small = right(pa(12, Y, q), D.factor(proj(proj(ry, 0), 0), q))
    limit = left(pa(12, suc(z), K), le_le(P.scale(suc(z), growth_le(small, 16)), bound))
    found = apply(inst(reading, z, hyp(LT(z, N))), limit, rem0)
    goal = Bex(t, mul(K, suc(z)), AND(residue(M, t, y), tracks(K, z, w, t, probe, step)))
    result = intro_all(idx, intros(flags, get(found, t, lambda lt, body: give(goal, t, lt, body))))
    assert result.f == compatible(q, m, Q, J, C, probe, step, E)
    return gens([q, m, Q, J, C], result)


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
