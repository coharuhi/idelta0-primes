"""Pay for the entire diagonal grid at the first doubled fitting width."""
from common import *
import ranks as A, smooth as S, room as F, coordinates as C
import polynomial as P, stride as T, reuse, sys
from field import vv


def degree(x):
    return F.nest(W.Z, lambda n: add(n, twice(x)), 32)


def budget(x, Q, ph, credit):
    # x=2h. Compare 64x with 9^12 x and 128x with x^8.
    p = twice_pos(ph)
    p2 = twice_pos(pa(6))
    p4 = twice_pos(p2)
    lo = plus_bounds(use(pa(7, F.h), ph), use(pa(7, F.h), ph))
    seven = F.nest(W.O, suc, 6)
    two9 = right(P.identity_eq(add(F.two, seven), F.nine), D.in_sum(F.two, seven))
    pn = at(D.zgt, W.expr[F.nine][1])
    v = V(3940)
    unit = at(gen(v, P.identity_eq(degree(v), F.nest(v, twice, 6))), x)

    def grow(bound, fac, pos, pt):
        # t <= u and 2 <= f give 2t <= fu
        t = D.data(bound)[1]
        return left(S.prod2(t), le_le(D.times_r(fac, pt), D.times_l(pos, bound)))
    a = pa(15, x)
    b = right(flip(pa(10, x)), pa(15, x))
    pt = p
    for _ in range(6):
        a, b = grow(a, two9, pn, pt), grow(b, lo, p, pt)
        pt = twice_pos(pt)
    for _ in range(6):
        a = le_le(a, D.factor(pn, D.data(a)[0]))
    space = left(flip(unit), le_le(a, credit))
    twice_b = grow(b, lo, p, pt)
    big = le_le(D.plus_l(D.data(pt)[1], use(pa(7, D.data(pt)[1]), pt)), twice_b)
    strict = le_lt(big, L(S.one_l(T.power(x, 8)), D.mul_lt(lt_trans(at(D.gt, W.O),
                   add_pos_left(F.two, p2)), lt_le(twice_pos(pt), twice_b))))
    width = L(lift(flip(unit), suc), strict)
    # span=Q*(x+1) <= (x+1)^11, hence span^2 <= (x+1)^32.
    s = suc(x)
    ps = at(D.zgt, x)
    ge = left(S.prod2(F.two), F.square_le(lo, p2, p))
    high = D.times_r(ge, lt_le(twice_pos(pt), twice_b))
    eq = at(gen(v, P.identity_eq(mul(mul(v, v), T.power(v, 8)), T.power(v, 10))), x)
    high = right(eq, high)
    span = mul(Q, s)
    le = pa(15, W.O)
    px = pa(6)
    for _ in range(10):
        le = le_le(D.times_r(weak_lt(at(D.gt, x)), px), D.times_l(ps, le))
        px = F.pprod(p, px)
    cap = left(pa(12, s, Q), D.times_l(ps, le_le(high, le)))
    pos = F.pprod(le_lt(pa(5, suc(degree(x))), width), ps)
    sq = F.square_le(cap, pos, lt_le(pos, cap))
    eq2 = at(gen(v, P.identity_eq(F.sq(T.power(v, 11)), T.power(v, 22))), s)
    all_ = right(eq2, sq)
    for _ in range(10):
        all_ = le_le(all_, D.factor(ps, D.data(all_)[0]))
    return all_, space, width


def derive():
    u = V(1803)
    h = F.h
    x = twice(h)
    Q = T.capacity(h)
    space = add(F.four, u)
    height, B, U, m, C0 = F.variables
    M, L0 = V(3852), V(401)
    maximum = at(reuse.copy('maximum8'), u)
    supply = reuse.copy('room')
    bounds = reuse.copy('stride')
    transfer = reuse.copy('transfer')
    dbl = S.dy_double()
    prod = S.dy_product(dbl, S.dy_half())
    one = S.dy_one()
    four = use(at(dbl, F.two), use(at(dbl, W.O), one))

    def found(lh, summary):
        fit, top = split(summary)
        dh, source = split(fit)
        ph = proj(dh, 0)
        px = twice_pos(ph)
        dx = use(at(dbl, h), dh)
        value = one
        for _ in range(8):
            value = use(at(use(at(prod, x), dx), D.data(proj(value, 0))[1]), value)
        dq = use(at(use(at(prod, F.four), four), T.power(x, 8)), value)

        def initial(lm, frame):
            return apply(at(supply, h, space, F.m0), dh, *split(frame, 4))
        room = get(source, F.m0, initial)

        def consume(params):
            *frame, credit, limit = split(params, 9)
            span, deg, strict = budget(x, Q, ph, credit)
            width, large, small, _ = split(apply(at(bounds, h, height), ph, credit), 4)
            ge = use(pa(7, x), px)
            order = weak_lt(le_lt(D.add_r(ge, W.O), large))
            big = le_lt(le_le(ge, D.in_sum(x, W.O)), large)
            pt = lt_le(twice_pos(pa(6)), order)
            cap = le_lt(F.square_le(small, pt, lt_le(pt, small)), limit)
            pC = lt_trans(twice_pos(pa(6)), frame[4])
            cb = pa(15, C0)
            for i in range(4):
                cb = le_le(cb, D.factor(pC, F.nest(C0, lambda t: mul(C0, t), i)))
            bound = le_le(weak_lt(le_lt(small, le_lt(D.factor(lt_le(pt, small), F.ceiling(x)), limit))),
                         le_le(cb, frame[5]))

            def pred(_, eq):
                add1 = trans(flip(eq), pa(3, W.O, M))
                lm = H(flip(add1), at(D.gt, M))
                high = use(at(D.pred, x, M), H(add1, large))
                move = proj(at(apply(at(transfer, height, B, U, m), *frame[:4]), Q, M), 1)
                endpoint = inst(apply(move, add1, big, bound, dq), x, D.bounded_succ(width))
                A.B, A.m, A.U = Q, M, U
                least = use(at(A.least(), x), endpoint)

                def point(ll, addr):
                    # An address at most P would witness Fit(2h), contradicting maximality.
                    short = hyp(LE(L0, space))
                    present = give(A.present(x, space), L0, D.bounded_succ(short), proj(addr, 0))
                    fit2 = -W.expr[at(top, x).f][1]
                    data = pair(dx, give(-W.expr[-fit2][2], M, lm, pack(high, add1, dq, present)))
                    more = prove_by_contra(short.f, add_pos_left(h, ph), use(at(top, x), data))
                    body = pack(high, add1, dq, addr, more, span, deg, strict, order, small, cap)
                    return give(Bex(L0, suc(U), body.f), L0, ll, body)
                witness = get(least, L0, point)
                return give(Bex(M, Q, witness.f), M, lm, witness)
            pred0 = IF(LT(W.O, Q), Bex(M, suc(Q), EQ(add(W.O, M), Q)))
            final = get(use(fact(pred0, line('pa', 4, W.O, Q, M)), big), M, pred)
            return pair(params, final)

        def expand(params, vs):
            if not vs:
                return consume(params)

            def got_one(p):
                result = expand(p, vs[1:])
                return choose(E(vs[0], result.f), vs[0], result)
            return unpack(params, vs[0], got_one)
        facts = pack(fit, top, expand(room, F.variables))
        return give(Bex(h, suc(space), facts.f), h, lh, facts)
    return gen(u, get(maximum, h, found))


if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    F.init(sys.argv[1])
    W.finish(derive())
