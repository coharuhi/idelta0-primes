"""A nonnegative affine change of tree values multiplies the local error by its slope."""
from tree_data import *


def prove():
    n, u, c, e, r, A, B, cap, fee = vv(2434, 9)
    hs = [*rules(n, u, c, e, r), LE(affine(A, B, c), cap), LE(mul(A, e), fee)]
    have, one, step, top, space, charge = map(hyp, hs)
    T = linear(entry, c, A, B)
    k, y, d, z, *_, p, q, a, b = vv(3622, 16)
    i, j, l = vv(2443, 3)
    C = suc(cap)
    pos = [(k, suc(n)), (y, u)]

    def take(li, t):
        val = affine(A, B, i)
        lt = under(le_le(D.add_r(P.scale(A, last_le(li)), B), space))
        raw = give(T(k, y, val), i, li, pair(t, refl(val)))
        return give(Bex(a, C, T(k, y, a)), val, lt, raw)
    full = intro_all(pos, get(many(have, *slots0(pos)), i, take))

    def equal(ls, fs):
        h, g = map(split, fs)
        same = apply(many(one, *slots0(pos), (i, ls[0]), (j, ls[1])), h[0], g[0])
        return combine(h[1], lift(same, lambda t: affine(A, B, t)), flip(g[1]))
    vals = [T(k, y, a), T(k, y, b)]
    single = intro_all([*pos, *ran([a, b], C)], intros(vals, choose_all(list(zip([i, j], map(hyp, vals))), equal)))
    edge = [(k, n), (d, u), (y, u), (z, u)]
    bits = [mask_at(k, d), change(u, d, y, z)]
    tests = [T(suc(k), y, p), T(k, y, a), T(k, z, b)]

    def branch(ls, fs):
        xs = [i, j, l]
        values = [p, a, b]
        before = apply(many(step, *slots0(edge), *zip(xs, ls)), *map(hyp, bits), *[proj(g, 0) for g in fs])
        target = parts(pairlaw(*[affine(A, B, t) for t in xs], fee), 2)

        def adjust(h, f):
            r, l = D.data(hyp(f))
            return setup_normal()[2](l, r, P.scale(A, h), charge, charge)
        result = pair(*[adjust(h, f) for h, f in zip(split(before), target)])
        for off, g in enumerate(fs):
            args = [v if k < off else affine(A, B, x) for k, (v, x) in enumerate(zip(values, xs))]
            result = rw(flip(proj(g, 1)), lambda t: pairlaw(*args[:off], t, *args[off + 1:], fee), result)
        return result
    next0 = choose_all(list(zip([i, j, l], map(hyp, tests))), branch)
    local = intro_all([*edge, *ran([p, a, b], C)], intros([*bits, *tests], next0))

    def root(li, record):
        h, g = split(record)
        same = use(many(top, (y, hyp(LT(y, u))), (i, li)), h)
        return trans(g, lift(same, lambda t: affine(A, B, t)))
    high = T(n, y, a)
    end = intro_all([(y, u), (a, C)], intro(high, get(hyp(high), i, root)))
    out = pack(full, single, local, end)
    assert out.f == conj(*rules(n, u, cap, fee, affine(A, B, r), mask_at, T))
    return gens([n, u, c, e, r, A, B, cap, fee], intros(hs, out))


if __name__ == '__main__':
    run(prove)
