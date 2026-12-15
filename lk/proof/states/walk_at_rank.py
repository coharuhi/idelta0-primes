"""One fixed short count denominator on the actual cube and with the terminal graph of decoded.lk."""
from walk_ends import *
from adaptive_layers import conditions
from height import floor_size


def prove():
    q, Q, J, b, Y = vv(2634, 5)
    Z, O = W.Z, W.O
    K, L, B, D0 = rep(q, 16), rep(Q, 16), rep(q, 15), rep(q, 13)
    C = floor_size(q)
    M, N = mul(C, Y), lift_size(Q, C)
    basic = [*AC.frame0([K]), smooth.dy(q), LE(num(16), q), LT(Z, Y), LE(mul(q, Y), Q)]
    dy, wide, py, low = map(hyp, basic[-4:])
    pq = proj(dy, 0)
    pD = grow_dy(smooth.products(), dy, 13)

    def pos(k):
        if k == 1:
            return pq
        d = pos(k // 2)

        def pair0(p, q):
            return D.L(pa(9, D.data(p)[1]), D.mul_l(p, q))
        t = pair0(d, d)
        return t if k % 2 == 0 else pair0(pq, t)
    pc = D.L(pa(9, square(q)), D.mul_l(pos(2), pos(12)))
    pm = D.L(pa(9, C), D.mul_l(pc, py))
    small = le_le(D.factor(pq, Y), low)
    short = le_le(right(pa(12, Y, q), D.factor(py, q)), low)
    size = le_le(P.scale(K, P.scale(C, small)), right(pa(12, L, mul(C, Q)), D.times_r(growth_le(short, 16), D.L(pa(9, C), D.mul_l(pc, lt_le(py, small))))))
    big = hyp(basic[-5])
    lt = le_le(wide, grow_le(pq, 15))
    cap = le_le(D.times_r(lt, lt_le(pq, grow_le(pq, 15))), big)
    little = le_le(D.factor(lt_le(pq, grow_le(pq, 15)), B), big)

    def edit(x, v):
        tag, args = PN.locate(x)
        if (tag, len(args)) in [(214, 2), (216, 4)]:
            return literal(tag, [q, Q, J, b, *args], v)
        return R(x, v)
    ends = at(expand.copy('walk_ends', edit), K, N, M, D0)
    counts = at(expand.copy('walk_counts', edit), *AC.frm, K, N, M, D0)
    inputs = conditions(ends, 11)
    assert inputs[7:9] == [pm.f, size.f] and inputs[-1] == pD.f
    extra = inputs[:7] + inputs[9:10] + [deterministic_letter(M)]
    controls = [*map(hyp, inputs[:7]), pm, size, hyp(inputs[9]), pD]
    valid = apply(ends, *controls)
    result = apply(counts, *map(hyp, AC.guards), cap, little, *controls, hyp(extra[-1]))
    return gens([*AC.frm, q, Q, J, b, Y], intros([*basic, *extra], pair(valid, result)))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
