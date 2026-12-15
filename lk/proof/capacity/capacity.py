"""Choose the width from available space instead of assuming an address table."""
from common import *
import smooth as S
import ranks as A
import count


def init(path, d):
    global Z, O, h, B, U, m, depth, two, four_, space, P, j, g, k, n, radix, unit, at_one, basic, extra, wide
    S.init(path)
    Z, O = W.Z, W.O
    A.Z, A.O = Z, O
    h, B, U, m = map(V, range(4))
    A.h, A.B, A.U, A.m = h, B, U, m
    depth = d
    two = twice(O)
    four_ = twice(two)
    space = V(330)
    P = add(four_, space)
    j, g, k, n, radix, unit, at_one, basic, extra, wide = map(V, range(331, 341))


def span(a):
    t = O
    for _ in range(depth):
        t = mul(a, t)
    return t


def base(a):
    return mul(four_, span(a))


def endpoint(a, r):
    return sub(sub(A.present(a, P), B, base(a)), m, r)


def param(a, r):
    return conj(LT(a, r), EQ(base(a), suc(r)), S.dy(base(a)), endpoint(a, r))


def fit(a):
    return AND(S.dy(a), Bex(m, base(a), param(a, m)))


def max_width(a):
    return W.A(g, IF(fit(g), LE(g, a)))


def fits_bound():
    # The endpoint certificate l=m*r+h, l<=x<=P implies h<=P.
    f = hyp(fit(k))
    l, r, x = map(V, range(342, 345))

    def tag(lx, body):
        def read(ll, data):
            def got(_, eq):
                lo = right(flip(eq), right(pa(3, k, mul(m, r)), D.in_sum(k, mul(m, r))))
                return le_le(lo, le_le(D.from_succ(l, x, ll), D.from_succ(x, P, lx)))
            return get(proj(data, 1), r, got)
        return get(proj(body, 1), l, read)

    def params(_, p):
        return get(split(p, 4)[3], x, tag)
    return gen(k, intro(f.f, get(proj(f, 1), m, params)))


def seed():
    # h=1, B=4, m=3, endpoint x=4 with l=1 and r=0.
    z = S.dy_one()
    twice_dy = S.dy_double()
    t = use(at(twice_dy, O), z)
    f = use(at(twice_dy, two), t)
    val = refl(O)
    for _ in range(depth):
        val = trans(lift(val, lambda r: mul(O, r)), pa(10, O))
    base_eq = trans(lift(val, lambda r: mul(four_, r)), pa(10, four_))
    rad = rw(flip(base_eq), S.dy, f)
    third = suc(two)
    inc = lt_trans(at(D.gt, O), at(D.gt, two))
    exact = trans(base_eq, flip(pa(2, two, O, O)))
    bound = H(flip(exact), at(D.gt, third))
    high = le_lt(D.in_sum(four_, space), at(D.gt, P))
    e1 = trans(pa(3, four_, O), lift(flip(trans(pa(10, base(O)), base_eq)), lambda x: add(O, x)))
    e2 = flip(trans(lift(pa(9, third), suc), S.zero_l(O)))
    l, r = V(280), V(281)
    tail = EQ(l, add(mul(third, r), O))
    cert = give(Bex(r, suc(four_), sub(tail, l, O)), Z, at(D.zgt, four_), e2)
    inner = AND(EQ(add(four_, l), add(O, mul(base(O), l))), Bex(r, suc(four_), tail))
    body = give(Bex(l, suc(four_), inner), O,
              lt_trans(inc, lt_trans(H(base_eq, bound), at(D.gt, four_))), pair(e1, cert))
    ep = give(endpoint(O, third), four_, high, pair(f, body))
    return pair(z, give(Bex(m, base(O), param(O, m)), third, bound, pack(inc, exact, rad, ep)))


def maximum():
    bound = fits_bound()
    first = seed()

    def I(w):
        return Bex(h, suc(P), AND(fit(h), Ball(g, suc(w), IF(fit(g), LE(g, h)))))

    def upper(y, w, proof):
        return gen(g, intros([LT(g, suc(w)), fit(g)], proof))
    low = le_le(D.from_succ(g, Z, hyp(LT(g, suc(Z)))), pa(5, O))
    start = give(I(Z), O, D.bounded_succ(use(at(bound, O), first)), pair(first, upper(O, Z, low)))
    test = fit(suc(j))
    chosen = hyp(test)
    lim = D.from_succ(g, suc(j), hyp(LT(g, suc(suc(j)))))
    take = give(I(suc(j)), suc(j), D.bounded_succ(use(at(bound, suc(j)), chosen)),
              pair(chosen, upper(suc(j), suc(j), lim)))

    def old(lt, body):
        fg = hyp(fit(g))
        hit = use(inst(proj(body, 1), g, hyp(LT(g, suc(j)))), fg)
        miss = absurd(rw(hyp(EQ(g, suc(j))), fit, fg), hyp(-test), LE(g, h))
        branch = cases(use(at(D.last, g, suc(j)), hyp(LT(g, suc(suc(j))))), hit, miss)
        return give(I(suc(j)), h, lt, pair(proj(body, 0), upper(h, suc(j), branch)))
    step = cases(count.exclude(test), take, get(hyp(I(j)), h, old))
    goal = Bex(h, suc(P), AND(fit(h), max_width(h)))

    def finish(lt, body):
        fg = hyp(fit(g))
        up = use(inst(proj(body, 1), g, D.bounded_succ(use(at(bound, g), fg))), fg)
        return give(goal, h, lt, pair(proj(body, 0), gen(g, intro(fg.f, up))))
    return gen(space, get(at(induction(j, I(j), start, step), P), h, finish))


def room():
    # For every t<h^d there is room to take another step in base 4*h^d.
    fh = hyp(S.dy(h))
    ph = proj(fh, 0)
    pos = pa(6)
    for _ in range(depth):
        pos = L(pa(9, h), D.mul_l(ph, pos))
    large = lt_trans(at(D.gt, O), add_pos_left(two, twice_pos(pa(6))))
    return gen(h, intro(fh.f, L(S.one_l(span(h)), D.mul_lt(large, pos))))


if __name__ == "__main__":
    import sys
    init(sys.argv[2], int(sys.argv[1]))
    W.finish(maximum())
