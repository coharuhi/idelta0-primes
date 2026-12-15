"""Least simultaneous marks are unique and advance by one radix exactly."""
from clockmarks import *


def prove():
    a, d, x, y, t, h = vv(3620, 6)
    Z, O = W.Z, W.O
    big, da = map(hyp, [LT(O, a), dy(a)])
    start, _, up, back = split(law(previous('clockmarks'), a, big, da), 4)

    def f(d, x):
        return clock(a, d).at(x)
    j = clock(a, d).earlier
    no = prove_by_contra(tick(a, O, j), hyp(LT(j, O)), use(pa(7, j), proj(proj(proj(hyp(tick(a, O, j)), 0), 0), 0)))
    first = pair(start, intro_all([(j, O)], no))
    present = hyp(Bex(x, suc(t), tick(a, d, x)))
    least = gens([d, t], intro(present.f, clock(a, d).choose(suc(t), present, x)))
    px, py = map(hyp, [f(d, x), f(d, y)])
    one = gens([d, x, y], intros([px.f, py.f], clock(a, d).single(x, y, px, py)))
    pd, short = map(hyp, [LT(Z, d), LT(d, a)])
    good, none = split(px)
    value = law(up, d, x, good)
    smaller = hyp(LT(j, mul(a, x)))
    current = hyp(tick(a, twice(d), j))

    def clash(_, data):
        hit, old = split(data)
        small = prove_by_contra(LE(x, h), L(flip(hit), smaller), P.scale(a, hyp(LE(x, h))))
        return absurd(old, inst(none, h, small), -current.f)
    # First derive a contradiction for every possible predecessor.
    failed = get(law(back, d, j, pd, short, current), h, clash)
    absent = prove_by_contra(current.f, current, failed)
    next0 = pair(value, intro_all([(j, mul(a, x))], absent))
    assert next0.f == f(twice(d), mul(a, x))
    advance = gens([d, x], intros([pd.f, short.f, px.f], next0))
    return gen(a, intros([big.f, da.f], pack(first, least, one, advance)))


if __name__ == '__main__':
    main(prove)
