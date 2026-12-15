"""Supply the arithmetic space for all 2 <= T <= (2h)^1024 from Fit(h)."""
from common import *
import smooth as S, ranks as A, polynomial as P, reuse
from construct import up
from field import vv


def sq(x):
    return mul(x, x)


def nest(x, f, n):
    for _ in range(n):
        x = f(x)
    return x


def frame(h, B, U, m):
    A.B, A.m = B, m
    return [LT(h, m), EQ(B, suc(m)), S.dy(B), A.present(h, U)]


def capacity(x):
    return mul(four, nest(O, lambda y: mul(x, y), 8))


def extra(x):
    return nest(x, lambda y: mul(nine, y), 12)


def ceiling(x):
    return nest(x, sq, 10)


def ready(height, B, U, m, C):
    return conj(*frame(height, B, U, m), LT(two, C), LE(nest(C, lambda x: mul(C, x), 4), B),
                LT(Z, height), LE(extra(twice(h)), height), LT(sq(ceiling(twice(h))), C))


def init(path):
    global Z, O, two, four, nine, sixteen, h, V0, m0, ph, base, dy, params, variables
    S.init(path)
    P.init()
    Z, O, two = W.Z, W.O, S.two
    A.Z, A.O = Z, O
    four, nine = twice(two), up(O)
    sixteen = sq(four)
    h, V0, m0 = vv(1800, 3)
    variables = vv(1200, 5)
    dy = hyp(S.dy(h))
    ph = proj(dy, 0)
    base = capacity(h)
    params = list(map(hyp, frame(h, base, V0, m0)))


def square_lt(lt, px, py):
    return lt_trans(D.mul_lt(lt, px), D.mul_l(py, lt))


def square_le(le, px, py):
    return le_le(D.times_r(le, px), D.times_l(py, le))


def pprod(pa_, pb):
    return L(pa(9, D.data(pa_)[1]), D.mul_l(pa_, pb))


def ladder(start, inc, n):
    p = pa(15, start)
    for i in range(n):
        p = le_le(p, inc[i])
    return p


def estimate(rs):
    # For radii r_j = D^(2^j), a=2h < D, hence a^2048 < r_11.
    p2 = twice_pos(pa(6))
    p4 = twice_pos(p2)
    span = mul(h, O)
    lower = right(flip(pa(10, h)), pa(15, h))
    for _ in range(7):
        lower = le_le(lower, D.factor(ph, span))
        span = mul(h, span)
    bigger = D.times_l(p4, lower)
    small = lt_le(L(S.prod2(h), D.mul_lt(add_pos_left(two, p2), ph)), bigger)
    base4 = right(pa(12, span, four), D.factor(lt_le(ph, lower), four))
    ps = [lt_le(p4, base4)]
    inc = []
    for r in rs[:-1]:
        inc.append(D.factor(ps[-1], r))
        ps.append(lt_le(ps[-1], inc[-1]))
    a = twice(h)
    pa_ = twice_pos(ph)
    cap = small
    for j in range(11):
        cap = square_lt(cap, pa_, ps[j])
        pa_ = pprod(pa_, pa_)
    c = rs[11]
    c2 = lt_le(lt_le(add_pos_left(two, p2), base4), ladder(base, inc, 11))
    pow4 = le_le(inc[11], inc[12])
    mul4 = lift(pa(11, c, c, sq(c)), lambda x: mul(c, x))
    fit = left(mul4, D.times_r(pow4, ps[13]))
    # Express four height doublings as multiplication by sixteen.
    v = V(1810)
    shift = gen(v, P.identity_eq(nest(v, twice, 4), mul(sixteen, v)))
    sev = nest(O, lambda t: add(t, O), 6)
    price = right(P.identity_eq(add(nine, sev), sixteen), D.in_sum(nine, sev))
    ge16 = square_le(base4, p4, ps[0])
    # height starts at h. After one doubling, it is at most r_1.
    ht = a
    pht = twice_pos(ph)
    heights = [h, ht]
    index = le_le(weak_lt(small), inc[0])
    credit = pa(15, ht)
    for j in range(1, 13):
        # If ht <= r_j then 16 ht <= r_j^2. The budget grows by 9.
        eq = at(shift, ht)
        index = left(flip(eq), le_le(D.times_r(ge16, pht), D.times_l(ps[j], index)))
        step = le_le(D.times_l(at(D.zgt, W.expr[nine][1]), credit), D.times_r(price, pht))
        credit = right(flip(eq), step)
        for k in range(4):
            ht, pht = twice(ht), twice_pos(pht)
            heights.append(ht)
        ge16 = le_le(ge16, inc[j])
    r = rs[13]
    one_r = lt_le(at(D.gt, O), le_le(D.in_sum(two, two), le_le(base4, ladder(base, inc, 13))))
    room = lt_le(D.add_l(r, one_r), left(S.prod2(r), D.times_r(D.discard(O, r, one_r), ps[13])))
    return heights, le_lt(D.add_r(index, O), room), c2, fit, pht, credit, cap


def theorem():
    rs = [base]
    for _ in range(14):
        rs.append(sq(rs[-1]))
    heights, room, c2, fit, positive, credit, cap = estimate(rs)
    expand = reuse.copy('square')
    longer = reuse.copy('tall')
    hyp0 = params
    w, m = V0, m0
    for r in rs[:-1]:
        hyp0 = split(apply(at(expand, h, r, w, m), *hyp0), 4)
        w, m = sq(w), add(mul(r, m), m)
    _, eqn, db, endpoint = hyp0
    B = rs[-1]
    high = use(at(D.pred, heights[-1], m), H(eqn, room))
    bounds = [high]
    for ht in reversed(heights[:-1]):
        bounds.insert(0, le_lt(D.in_sum(ht, ht), bounds[0]))
    for ht, ok in zip(heights[:-1], bounds):
        endpoint = apply(at(longer, ht, B, w, m), ok, eqn, db, endpoint)
        w = sq(w)
    result = pack(high, eqn, db, endpoint, c2, fit, positive, credit, cap)
    # Keep the new parameters outside all subsequent bounded inductions.
    target = ready(*variables)
    targets = []
    for var in reversed(variables):
        target = E(var, target)
    for var, term in zip(variables, [heights[-1], B, w, m, rs[11]]):
        targets.append((target, term))
        target = W.sub(W.expr[target][2], var, term)
    for f, t in reversed(targets):
        result = choose(f, t, result)
    return gens([h, V0, m0], intros([dy.f] + [p.f for p in params], result))


if __name__ == '__main__':
    import sys
    init(sys.argv[1])
    W.finish(theorem())
