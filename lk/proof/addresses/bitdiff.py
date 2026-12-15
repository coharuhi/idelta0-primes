"""Different words differ at a dyadic bit. Use the first common interval."""
from common import *
from definitions import Least
from field import vv
import smooth as S
from row import by_cases


def same(a, b):
    return AND(IF(a, b), IF(b, a))


def interval(t, p, x):
    return AND(LE(mul(t, p), x), LT(x, mul(t, suc(p))))


def low(k, p, x):
    return LT(x, add(mul(twice(k), p), k))


def bit(k, x):
    p = V(3832)
    return Bex(p, suc(x), AND(interval(twice(k), p, x), -low(k, p, x)))


def upper(k, p, x, px, hi):
    return give(bit(k, x), p, D.bounded_succ(le_le(D.factor(twice_pos(hi), p), proj(px, 0))),
                pair(px, hyp(-low(k, p, x))))


def lower(k, p, x, px, hi):
    b = bit(k, x)
    v = V(3841)

    def got(lv, data):
        r, right_ = split(data)
        eq = D.compare(twice_pos(hi), p, v, *split(px), *split(r))
        return rw(flip(eq), lambda j: -low(k, j, x), right_)
    return prove_by_contra(b, hyp(low(k, p, x)), get(hyp(b), v, got))


def prove():
    L0, x, y, k, t, p = vv(3833, 6)
    Z, O = W.Z, W.O
    dy = hyp(S.dy(L0))
    ne = hyp(-EQ(x, y))

    def common(t):
        return Bex(p, suc(x), AND(interval(t, p, x), interval(t, p, y)))

    def good(t):
        return AND(S.dy(t), common(t))

    def interval0(z):
        return pair(left(flip(pa(9, L0)), pa(5, z)),
            H(flip(trans(lift(S.zero_l(O), lambda b: mul(L0, b)), pa(10, L0))), hyp(LT(z, L0))))
    both = pair(interval0(x), interval0(y))
    first = pair(dy, give(common(L0), Z, at(D.zgt, x), both))
    exists = give(Bex(t, suc(L0), good(t)), L0, at(D.gt, L0), first)
    minimum = Least(good).choose(suc(L0), exists, t)
    goal = Bex(k, suc(L0), AND(S.dy(k), -same(bit(k, x), bit(k, y))))

    def found(lt, info):
        (dt, pq), before = split(proj(info, 0)), proj(info, 1)

        def pair_seen(lp, both):
            a, b = split(both)

            def on_one(z, pr, et):
                u, v = split(rw(et, lambda n: interval(n, p, z), pr))
                return D.anti(D.from_succ(z, p, H(S.one_l(suc(p)), v)), left(S.one_l(p), u))
            et = hyp(EQ(t, O))
            bad = trans(on_one(x, a, et), flip(on_one(y, b, et)))
            neq = prove_by_contra(et.f, bad, ne)
            ge = use(pa(7, t), proj(dt, 0))
            big = with_le(ge, lambda l: l, lambda e: absurd(flip(e), neq, LT(O, t)))

            def half(_, e):
                dk = use(at(S.dy_half(), k), rw(flip(e), S.dy, dt))
                pk = proj(dk, 0)
                lk = H(e, add_pos_left(k, pk))
                not_common = inst(before, k, lk)
                xx = rw(flip(e), lambda z: interval(z, p, x), a)
                yy = rw(flip(e), lambda z: interval(z, p, y), b)
                top = twice(p)
                floor = combine(distribute_right(k, k, p), flip(pa(14, k, p, p)))
                middle = trans(lift(floor, lambda z: add(z, k)), flip(D.succmul(k, top)))
                end = combine(distribute_right(k, k, suc(p)), flip(pa(14, k, suc(p), suc(p))),
                            lift(four(p, O, p, O), lambda z: mul(k, z)),
                            lift(flip(pa(2, top, O, O)), lambda z: mul(k, z)))

                def bottom(z, reg):
                    return pair(left(floor, proj(reg, 0)), H(middle, hyp(low(k, p, z))))

                def high(z, reg):
                    return pair(left(middle, hyp(-low(k, p, z))), H(end, proj(reg, 1)))
                flag = hyp(same(bit(k, x), bit(k, y)))

                def clash(j, xa, ya):
                    bound = D.bounded_succ(le_le(D.factor(pk, j), proj(xa, 0)))
                    witness = pair(dk, give(common(k), j, bound, pair(xa, ya)))
                    return absurd(witness, not_common, -flag.f)

                def small_x(_):
                    return by_cases(low(k, p, y), lambda l: clash(top, bottom(x, xx), bottom(y, yy)),
                        lambda r: prove_by_contra(flag.f, use(proj(flag, 1), upper(k, p, y, yy, pk)), lower(k, p, x, xx, pk)))

                def big_x(_):
                    return by_cases(low(k, p, y), lambda l: prove_by_contra(flag.f,
                        use(proj(flag, 0), upper(k, p, x, xx, pk)), lower(k, p, y, yy, pk)),
                        lambda r: clash(suc(top), high(x, xx), high(y, yy)))
                failed = by_cases(low(k, p, x), small_x, big_x)
                return give(goal, k, lt_trans(lk, lt), pair(dk, failed))
            return get(S.is_even(dt, big), k, half)
        return get(pq, p, pair_seen)
    ans = get(minimum, t, found)
    return gen(L0, intro(dy.f, intro_all([(x, L0), (y, L0)], intro(ne.f, ans))))


if __name__ == '__main__':
    import sys
    S.init(sys.argv[1])
    W.finish(prove())
