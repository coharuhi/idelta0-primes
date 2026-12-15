"""Install the actual low-digit word graph at all sixteen columns of the exact count."""
from padded_hits import *
import affine_counts as AC


def prove():
    K, N, M, D0, d, y, *neighbors = vv(2612, 14)
    B = num(16)
    n = rep(D0, 2)
    p = rep(d, 2)
    U = mul(B, p)
    frame = AC.frame0([mul(B, n), n])
    origin = [y] * 8 + neighbors
    hs = [*walk_conditions(K, N, M, D0), smooth.dy(D0), deterministic_letter(M)]
    gates = [letter0(M, num(i), v, y0) for i, (v, y0) in enumerate(zip([y] * 16, origin))]
    idx = [(d, suc(D0)), (y, M), *[(v, M) for v in neighbors]]
    ld, ly, *lvs = [t for _, t in slots0(idx)]
    dy, fit = map(hyp, [smooth.dy(d), LE(U, n)])
    prior = apply(at(reuse.copy('padded_hits'), K, N, M, D0), *map(hyp, hs))
    links = []
    j = V(711)
    for i, (v, lv) in enumerate(zip(origin, [ly] * 8 + lvs)):
        lt = le_lt(IB.derive(num(i), num(15), pa(5, num(15 - i))), at(D.gt, num(15)))
        before = many(prior, (d, ld), (num(i), lt), (y, ly), (v, lv))
        link = apply(before, dy, fit, hyp(gates[i]))
        links.append(intro_all([(j, n)], at(link, j)))

    def fill(t, v):
        tag, args = PN.locate(t)
        if v == W.Z and len(args) == 1:
            if tag == 151:
                return padded(K, N, M, U, args[0], y)
            if tag in range(152, 168):
                return padded(K, N, M, p, args[0], origin[tag - 152])
        return R(t, v)
    lazy = at(expand.copy('lazy_count', fill), *AC.frm, n)
    pn = lt_le(proj(hyp(hs[-2]), 0), grow_le(proj(hyp(hs[-2]), 0), 2))
    ans = apply(lazy, *map(hyp, frame), pn, *links)
    out = ans
    return gens([*AC.frm, K, N, M, D0], intros([*frame, *hs], intro_all(idx, intros([dy.f, fit.f, *gates], out))))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
