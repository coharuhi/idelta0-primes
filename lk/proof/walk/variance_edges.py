"""Both directions of the interface to the four old shears and four old flips."""
from shear_rows import *


def old_move(k, M, x, z, t, loc):
    if k < 12:
        return graph(M, lambda j: wire(k, M, x, j, z, loc), z, t)
    d = V(1707)
    return Bex(d, M, AND(loc(num(k - 12), d), change(M, d, z, t)))


def prove(row0, wires, order0):
    N, A0, M, v, x, z, t, d = vv(2201, 8)
    j = V(2450)
    Z, O = W.Z, W.O
    hs = row_hs(N, A0, M, v, x)
    pa0, unit, total, once, step, le, sq, root = map(hyp, hs)
    rows0 = law(row0, N, A0, M, v, x, *map(hyp, hs))
    top, each, same, diff, _, _, _ = split(rows0, 7)
    shear = law(wires, N, A0, M, v, x, *map(hyp, hs))
    n = twice(rows(x))
    norm, adj, derive = setup_normal()

    def loc(i, d):
        return position(A0, i, d)

    def fixed(k):
        a, b = old_move(k, M, x, z, t, loc), edge(k, M, z, t)
        if k < 12:
            lj, dj = map(hyp, [LT(j, M), dy(j)])
            mask0 = split(law(shear, z, j, lj), 4)[k - 8]
            match = xor_lift(same_bit(bit(j, z)), mask0)

            def direction(src, proof):
                return intro_all([(j, M)], intro(dj.f, join(law(src, j, lj, dj), proof)))
            return equiv(a, b, direction(hyp(a), match), direction(hyp(b), reflect(match)))
        idx = num(k - 12)
        li = lt_le(at(D.gt, idx), derive(suc(idx), n, *[pa(5, x)] * 2, pa(5, num(15 - k))))

        def identity(ld, p):
            return law(same, idx, li, d, ld, flip_index(k), under0[k - 12], p, fixed0[k - 12])

        def forward(ld, body):
            p, move = split(body)
            return rw(identity(ld, p), lambda r: change(M, r, z, t), move)

        def back(ld, data):
            p = proj(data, 1)
            move = rw(flip(identity(ld, p)), lambda r: change(M, r, z, t), hyp(b))
            return give(a, d, ld, pair(p, move))
        return equiv(a, b, get(hyp(a), d, forward), get(inst(each, idx, li), d, back))
    # Four successive masks are strictly below M by the order theorem.
    under0 = []
    fixed0 = []
    raw = pack(Y.dy_one(), pa0, unit)
    order = proj(law(order0, N, A0, pa0, unit, total, once, step), 1)
    dm, ln, _ = split(top, 3)
    high = le_le(use(pa(7, M), proj(dm, 0)), le)
    for m in range(4):
        idx = num(m)
        mask0 = moved(O, m)
        li = lt_le(at(D.gt, idx), derive(suc(idx), n, *[pa(5, x)] * 2, pa(5, num(3 - m))))
        order1 = law(order, mask0, under(high), M, under(le), idx, split(raw, 3)[1], n, ln, raw, top)
        small = use(proj(order1, 1), li)
        equal = norm(mask0, flip_index(m + 12))
        under0.append(L(equal, small))
        fixed0.append(rw(equal, lambda t: loc(idx, t), raw))
        if m < 3:
            raw = next_pos(step, mask0, idx, A0, lt_le(small, le), raw)
            high = le_le(spacing(mask0, M, rw(flip(equal), dy, proj(fixed0[-1], 0)), dm, small), le)
    out = pack(*(fixed(k) for k in range(8, 16)))
    return gens([N, A0, M, v, x], intros(hs, pack(top, each, same, diff, gens([z, t], out))))


if __name__ == '__main__':
    certify(prove)
