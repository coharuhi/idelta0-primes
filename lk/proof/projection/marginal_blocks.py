"""Charge the actual aligned sum over affine labels against W times the terminal root."""
from terminal_data import *


def prove():
    vs, hs, clock, forest, mean, leaf = transform(False)
    N, A0, n, u, w, s, f, c = vs
    K = mul(w, w)
    a, C, g, e = mul(K, s), mul(w, s), mul(K, f), mul(w, f)
    T = forest_sum(w, s, field(False))
    raw = at(plug_comparison('scaled_blocks', [T, entry]), N, A0, n, u, a, C, g, e, W.O, w)
    y, z, x = V(1501), *vv(1510, 2)
    idx = [(y, u), (z, suc(a)), (x, suc(C))]
    flags = [T(W.O, y, z), entry(W.Z, y, x)]
    same = apply(many(leaf, *slots0(idx)), *map(hyp, flags))
    proper = intro_all(idx, intros(flags, trans(Y.one_l(z), same)))
    known = use_arguments(raw, [*clock, *forest, *mean, proper])
    roots = [T(u, W.Z, z), entry(n, W.Z, x)]
    both = apply(many(known, *slots0(idx[1:])), *map(hyp, roots))
    answer = rw(Y.one_l(z), lambda v: deviation(v, mul(w, x), scaled_error(n, g, e, W.O, w)), both)
    return gens([*frame(), *vs], intros(hs, intro_all(idx[1:], intros(roots, answer))))


if __name__ == '__main__':
    run(prove)
