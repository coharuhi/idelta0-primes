"""Specialize the controls and probe laws to the same actual scale. Supply every count guard."""
from walk_controls import *
from sized import oldradix, stop, family, limit
from domains import endrank, rank
from height import floor_size
from lift_budget import lift_size
from precision import power


def rank_hyp(h, b, m, J, Q, y):
    q = radix(up(h))
    return [oldradix(b, h), stop(b, h), *family(b, h, m), LE(Q, b), endrank(q, J, Q), dy(y), LE(mul(q, y), Q)]


def scale(h, b, m):
    return [h, rep(radix(h), 20), rep(limit(b), 20), m]


def prove(probes, ctrl):
    h, b, m, J, Q, y = vv(2040, 6)
    O = W.O
    hs = rank_hyp(h, b, m, J, Q, y)
    old, miss, *fields = map(hyp, hs)
    lq, top, dy0, small = fields[-4:]
    q = radix(up(h))
    high = rep(h, 17)
    B, U = scale(h, b, m)[1:3]
    pred = suc(up(h))

    def ranked(v):
        return get(fields[3], v, lambda lv, r: give(Bex(v, suc(U), rank(B, m, h, v)), v, lv, r))
    guards = [*fields[:3], ranked(V(282)), *fields[4:6]]
    dq = fields[7]
    pq = proj(dq, 0)
    cap = inst(fields[11], O, under(le_le(use(pa(7, q), pq), grow_le(pq, 18))))
    _, adjust, _ = setup_normal([q])

    def space(k):
        size = power(q, k)
        chain0 = pa(15, size)
        for i in range(k, 10):
            add0 = adjust(D.factor(pq, power(q, i)), power(q, i), power(q, i + 1))
            chain0 = le_le(chain0, add0)
        return right(flip(pa(10, power(q, 10))), chain0)
    ready = le_lt(P.scale(high, le_le(use(pa(7, q), pq), space(1))), cap)
    room = le_lt(P.scale(high, D.left(flip(pa(10, power(q, 8))), space(8))), cap)
    zero = proj(law(previous('no_wrap'), b, h, dq, miss), 0)
    w = V(1145)
    zeroQ = intro_all([(w, suc(Q))], inst(zero, w, lt_le(hyp(LT(w, suc(Q))), D.add_r(lq, O))))

    def read(_, data):
        lt0, e, _, tag = split(data, 4)
        x = V(1490)
        exact = cancel_left(combine(pa(3, O, x), flip(e), pa(3, pred, O)), x, pred)
        return pair(H(exact, lt0), rw(exact, lambda i: rank(q, i, J, Q), tag))
    short, rank0 = split(get(top, V(1490), read))
    low, dr, _, _ = split(old, 4)
    q16 = setup_normal()[2](num(16), q, P.scale(num(4), low), pa(5, num(48)))
    lengths = [*guards, ready, fields[10]]
    info = law(probes, h, B, U, m, q, pred, J, Q, *lengths, room, short, refl(q), dq, rank0, zeroQ, q16)
    single, exists, separate = split(info, 3)
    prod = Y.products()
    three = mult(prod, dq, grow_dy(prod, dq, 1))
    twelve = grow_dy(prod, three, 2)
    dc = mult(prod, grow_dy(prod, dq, 1), twelve)
    dQ = proj(rank0, 0)
    dn = mult(prod, mult(prod, dc, dQ), grow_dy(prod, dQ, 16))
    dm = mult(prod, dc, dy0)
    N, M = lift_size(Q, floor_size(q)), mul(floor_size(q), y)
    controls = law(ctrl, h, b, m, N, M, low, dr, *fields[:3], ranked(V(3638)), dn, dm)
    unit, letters, works, steps, det, one, named = split(controls, 7)
    basic = [*lengths, dq, q16, proj(dy0, 0), small]
    extra = [single, exists, unit, letters, works, steps, separate, det, one]
    return gens([h, b, m, J, Q, y], intros(hs, pack(pack(*basic, *extra), named)))


if __name__ == '__main__':
    certify(prove)
