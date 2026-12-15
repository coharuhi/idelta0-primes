"""The last interval width is a legitimate endpoint for the common tree layout."""
from top_indices import *
from top_layout import *
from covered_layout import site, layout_vars, instance
from precision import power


def power_dy(dq, i, prod):
    if i == 1:
        return dq
    x = power_dy(dq, i // 2, prod)
    r = mult(prod, x, x)
    return mult(prod, dq, r) if i % 2 else r


def top_parameters():
    return vv(2217, 5)


def top_data(h, b, Q, n0, m0, H1, n):
    M, A, loc = site(h, b, Q, Q, n0, m0, H1, n)
    q, K, D0, A, N, T = dimensions(h, b, Q)
    F = indexing(K, n0, D0, m0, T, H1)
    return [*numbering(N, A, F), LE(M, N), loc(n, M), LT(W.Z, n), *layout(M, n, loc), covers(n, M, loc)]


def prove(tables):
    h, b, m, J, Q = fields = top_parameters()
    q, K, D0, A, N, T = dimensions(h, b, Q)
    M = mul(floor_size(q), Q)
    hs = outer_hs(*fields)
    known = law(tables, *fields, *map(hyp, hs))
    idx = layout_vars(h, b, Q)
    n0, m0, H1, n = [v for v, _ in idx]
    args = [h, b, Q, n0, m0, H1, n]
    dq = hyp(hs[9])
    prod = Y.products()

    def read(_, p):
        return proj(split(p, 4)[-1], 0)
    dQ = get(hyp(hs[-1]), V(2530), read)
    dC = mult(prod, power_dy(dq, 2, prod), power_dy(dq, 12, prod))
    dM = mult(prod, dC, dQ)
    pos = proj(grow_dy(prod, dQ, 16), 0)
    bound = right(pa(12, rep(Q, 16), M), D.factor(pos, M))
    norm, adj, derive = setup_normal([q])
    lower = lt_le(at(D.gt, W.O), derive(twice(W.O), q, hyp(hs[8]), pa(5, num(10))))
    qC = right(norm(mul(power(q, 13), q), floor_size(q)), D.factor(proj(power_dy(dq, 13, prod), 0), q))
    large = lt_le(lower, le_le(qC, right(pa(12, Q, floor_size(q)), D.factor(proj(dQ, 0), floor_size(q)))))
    layout0 = instance('top_layout')

    def opened(ln0, lm0, lH1, p):
        laws0 = split(p, 4)

        def final(ln, record):
            end = pack(dM, ln, record)
            res = law(layout0, K, n0, D0, m0, T, H1, N, A, n, M, *laws0, bound, end, large)
            full = pack(*laws0, bound, end, res)
            assert full.f == conj(*top_data(*args))
            return join_ex(idx, full, ln0, lm0, lH1, ln)
        return get(law(laws0[1], M, under(bound), dM), n, final)
    return gens(fields, intros(hs, wrap_ex(known, [n0, m0, H1], opened)))


if __name__ == '__main__':
    certify(prove)
