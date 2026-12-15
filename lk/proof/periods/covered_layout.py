"""One arithmetic layout for a whole rank. The free graph in the lane theorem is expanded in LK."""
from rank_square import *
from locations import covers
from variance_edges import position, layout, rows, old_move, next_pos


def site(h, b, Q, y, n, m0, H1, x):
    q, K, D0, A0, N, T = dimensions(h, b, Q)
    M = mul(floor_size(q), y)
    loc0 = indexing(K, n, D0, m0, T, H1)

    def loc(i, d):
        return position(A0, i, d, loc0)
    return M, A0, loc


def layout_data(h, b, Q, y, n, m0, H1, x):
    M, A0, loc = site(h, b, Q, y, n, m0, H1, x)
    size = twice(rows(x))
    return [loc(size, M), *layout(M, size, loc)]


def edges_at(h, b, Q, y, n, m0, H1, x):
    M, A0, loc = site(h, b, Q, y, n, m0, H1, x)
    z, t = vv(2206, 2)
    return W.All([z, t], conj(*(iff(old_move(k, M, x, z, t, loc), edge(k, M, z, t)) for k in range(8, 16))))


def layout_vars(h, b, Q):
    q, K, D0, A0, N, T = dimensions(h, b, Q)
    n, m0, H1, x = vv(2230, 4)
    return [(n, K), (m0, D0), (H1, D0), (x, A0)]


def certificate(h, b, Q, y, n, m0, H1, x):
    q, K, D0, A0, N, T = dimensions(h, b, Q)
    M, A0, loc = site(h, b, Q, y, n, m0, H1, x)
    return conj(covers(twice(rows(x)), M, loc), LE(M, N), *numbering(N, A0, indexing(K, n, D0, m0, T, H1)))


def instance(name):
    slots = vv(2240, 6)
    W.subst_lemma = cache(W.subst_lemma)
    return gens(slots, expand.copy(name, indexing(*slots)))


def prove(tables, squares):
    h, b, m, J, Q, y, j = fields = vv(2217, 7)
    hs = actual_hs(*fields)
    q, K, D0, A0, N, T = dimensions(h, b, Q)
    M = mul(floor_size(q), y)
    bound, root = split(law(squares, *fields, *map(hyp, hs)))
    known = law(tables, *fields[:6], *map(hyp, hs[:-1]))
    idx = layout_vars(h, b, Q)
    n, m0, H1, x = [v for v, _ in idx]
    v, w, u, t = vv(2234, 4)
    args = [h, b, Q, y, n, m0, H1, x]
    desired = nested(idx, AND(certificate(*args), conj(*layout_data(*args), edges_at(*args))))
    pa0 = proj(grow_dy(Y.products(), hyp(hs[9]), 3), 0)
    program = instance('numbered_lanes')
    complete = instance('mask_cover')

    def table(ln, lm, lh, info):
        first, total, one, step = split(info, 4)
        loc = indexing(K, n, D0, m0, T, H1)

        def marked(i, d):
            return position(A0, i, d, loc)
        ready = at(program, K, n, D0, m0, T, H1, N, A0, M, v, x)

        def square0(lv, p):
            dv, sq, low = split(p, 3)
            small = le_le(last_le(lv), bound)

            def divide(d, dd, ld, var, fn):
                def got(_, e):
                    return fn(var, law(row.half, var, rw(flip(e), dy, dd)), e)
                return get(Y.is_even(dd, ld), var, got)

            def half(w, dw, eq0):
                high = Y.halve_le(left(setup_normal()[0](num(4), twice(twice(W.O))), right(flip(eq0), low)))

                def quarter(u, du, eq1):
                    a = H(eq1, add_pos_left(u, proj(du, 0)))
                    b0 = H(eq0, add_pos_left(w, proj(dw, 0)))
                    lw = lt_le(b0, small)
                    lu = lt_trans(a, lw)

                    def choose(lx, r):
                        def jump(d, k, e, lt, f):
                            dd, lk, g = split(f, 3)
                            l, p0 = split(law(step, d, lt, k, lk, dd, g))
                            return rw(e, lambda a: marked(suc(k), a), pack(dbl(d, dd), l, p0))
                        once = jump(u, x, eq1, lu, pack(du, lx, r))
                        twice0 = jump(w, suc(x), eq0, lw, once)
                        here = rw(eq(suc(suc(x)), rows(x)), lambda i: marked(i, v), twice0)
                        out = apply(ready, pa0, first, total, one, step, bound, sq, here)
                        cover = law(complete, K, n, D0, m0, T, H1, N, A0, M, twice(rows(x)),
                                  pa0, first, total, one, step, bound, proj(out, 0))
                        extra = pack(cover, bound, first, total, one, step)
                        return witness(desired, n, ln, m0, lm, H1, lh, x, lx, pair(extra, out))
                    return get(law(total, u, under(weak_lt(lu)), du), x, choose)
                return divide(w, dw, lt_le(at(D.gt, W.O), high), u, quarter)
            return divide(v, dv, lt_le(at(D.gt, W.O), le_le(setup_normal()[2](twice(W.O), num(4), pa(5, num(2))), low)), w, half)
        return get(root, v, square0)
    return gens(fields, intros(hs, wrap_ex(known, [n, m0, H1], table)))


if __name__ == '__main__':
    certify(prove)
