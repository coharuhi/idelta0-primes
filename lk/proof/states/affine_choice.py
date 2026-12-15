"""Prescribed (nonadaptive) word evaluation determines a unique next word, whenever defined."""
from unique_tape import *
from images import respects, top_tests
from transition import propagation
from projection_action import code


def fixed(j, h, x, v):
    return literal(213, [j, h, x], v)


def walk(j, Y, w, t, y, u):
    return literal(209, [j, Y, w, t, y], u)


def fan(q, Q, J, C, b):
    return q, Q, J, C, b, rep(q, 15), rep(q, 16), rep(Q, 16)


def choice(q, m, Q, C, j, h, x, l, w, F=fixed):
    Y, v, c, u = vv(4085, 4)
    B = rep(q, 15)
    M = mul(C, Y)
    return Bex(Y, suc(Q), Bex(v, mul(C, Q), Bex(c, q, Bex(u, M,
          conj(rank(q, m, j, Y), LE(mul(q, Y), Q), F(suc(j), h, x, v), EQ(v, ap(M, c, u)), LT(w, B), code(B, c, l, w))))))


def functional(Q, J, C, b, F=fixed):
    j, h, x, v, u = vv(4089, 5)
    L, N = rep(Q, 16), mul(C, Q)
    return every([(j, suc(J)), (h, L), (x, twice(b)), (v, N), (u, N)], [F(j, h, x, v), F(j, h, x, u)], EQ(v, u))


def prove():
    q, m, Q, J, C, b, x, Y, v, c, u, R0, v0, c0, u0 = vv(2700, 15)
    j, h, l, w, z = vv(4065, 5)
    Z, O = W.Z, W.O
    _, _, _, _, _, B, K, L = fan(q, Q, J, C, b)
    guards = base_laws(q, m, J, Q)
    hs = [*guards, LT(Z, C), functional(Q, J, C, b)]
    *base, pc, fun = map(hyp, hs)
    _, _, solo, _ = split(apply(at(reuse.copy('rank_table'), q, m, J, Q), *base), 4)
    pq = proj(base[2], 0)
    pb = lt_le(pq, grow_le(pq, 15))
    labels = proj(use(at(reuse.copy('unpack_label'), B), pb), 1)
    idx = [(j, J), (h, L), (l, K), (w, K), (z, K)]
    lj, lh, ll, lw, lz = [p for _, p in slots0(idx)]
    lx = hyp(LT(x, twice(b)))

    def chosen(j, h, x, l, w):
        return choice(q, m, Q, C, j, h, x, l, w)
    a, d = map(hyp, [chosen(j, h, x, l, w), chosen(j, h, x, l, z)])

    def compare(ly, lv, lc, lu, first, ly0, lv0, lc0, lu0, second):
        rank0, _, fv, ev, sw, word = split(first, 6)
        rank1, _, fv0, ev0, sz, word0 = split(second, 6)
        eqY = apply(many(solo, (j, lt_trans(lj, at(D.gt, J))), (Y, ly), (R0, ly0)), rank0, rank1)
        eqv = apply(many(fun, (suc(j), add_lt(lj, O)), (h, lh), (x, lx), (v, lv), (v0, lv0)), fv, fv0)
        M = mul(C, Y)
        pm = D.L(pa(9, C), D.mul_l(pc, proj(proj(rank0, 0), 0)))
        lu1 = H(lift(flip(eqY), lambda t: mul(C, t)), lu0)
        also = trans(eqv, rw(flip(eqY), lambda t: EQ(v0, ap(mul(C, t), c0, u0)), ev0))
        _, eqc = same(M, v, pm, u, c, lu, ev, u0, c0, lu1, also)
        read = rw(flip(eqc), lambda t: code(B, t, l, z), word0)
        return apply(many(proj(at(labels, c), 1), (l, ll), (w, sw), (z, sz)), word, read)
    check = wrap_ex(a, [Y, v, c, u], lambda *ar: wrap_ex(d, [R0, v0, c0, u0], lambda *bs: compare(*ar, *bs)))
    res = intro_all(idx, intros([a.f, d.f], check))
    assert res.f == determinate(K, J, L, x, chosen)
    return gens([q, m, Q, J, C, b], intros(hs, intro_all([(x, twice(b))], res)))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
