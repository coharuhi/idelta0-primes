"""Both cross-lane shears on an arbitrary interleaved bit layout."""
from shear_change import *
import shear_change as SC


def setup(path):
    SC.start(path)
    global n, u, V0, B, e, k, l, d, y, z, a, b, c, r, p, t, i, j, Z, O, h, g, v, delta, f0, f1, N, high
    n, u, V0, B, e, k, l, d, y, z, a, b, c, r, p, t, i, j = vv(3550, 18)
    Z, O = W.Z, W.O
    h, g, v = vv(3580, 3)
    delta, f0, f1 = vv(3600, 3)
    high = add(n, delta)
    N = twice(high)


def addr(i, a):
    return add(twice(i), a)


def loc(i, d):
    return R(sums.address(4, [i]), d)


def into(i):
    return addr(add(i, delta), f0)


def outof(i):
    return addr(i, f1)


def control(i, y):
    j = V(3603)
    return Bex(j, u, AND(loc(outof(i), j), bit(j, y)))


def edit(p, q):
    tag, xs = locate(p)
    if tag == 34 and len(xs) == 1:
        return loc(into(xs[0]), q)
    if tag == 33 and len(xs) == 2 and q == Z:
        return control(*xs)
    return R(p, q)


def layout():
    k, l, i, j = vv(3055, 4)
    supplies = Ball(k, N, Bex(i, u, AND(Y.dy(i), loc(k, i))))
    same = every([(k, N), (i, u), (j, u)], [loc(k, i), loc(k, j)], EQ(i, j))
    diff = every([(k, N), (l, N), (i, u)], [loc(k, i), loc(l, i)], EQ(k, l))
    return [supplies, same, diff]


def consecutive(i, j, l, r, lt, small):
    # 2i+l < 2j+r when i<j and l<=1.
    upper = D.plus_l(twice(i), small)
    mid = P.identity_eq(add(suc(i), i), suc(twice(i)))
    step = D.add_l(suc(i), at(D.gt, i))
    gap = L(mid, step)
    base = le_lt(upper, gap)
    scale = D.discard(i, j, lt)
    end = le_le(P.plus(scale, scale), D.in_sum(twice(j), r))
    return lt_le(base, end)


def separate(i, j, x, y, sx, sy, different):
    eq = hyp(EQ(addr(i, x), addr(j, y)))

    def low(lt):
        le = consecutive(i, j, x, y, lt, sx)
        return prove_by_contra(eq.f, le, same_le(flip(eq)))

    def high(lt):
        le = consecutive(j, i, y, x, lt, sy)
        return prove_by_contra(eq.f, le, same_le(eq))

    def same(equal):
        current = rw(flip(equal), lambda j: EQ(addr(i, x), addr(j, y)), eq)
        both = cancel_left(current, x, y)
        return prove_by_contra(eq.f, both, different)
    return tri(i, j, low, same, high)


def inputs():
    return [LE(f0, O), LE(f1, O), -EQ(f0, f1), *layout()]


def schedule0():
    left0, right0, diff, each, one, distinct = map(hyp, inputs())
    li, lj, ld, lh = [hyp(LT(x, t)) for x, t in ((i, n), (j, n), (d, u), (h, u))]

    def before(i, lt, read):
        if read:
            row = i
            low = lt_le(lt, D.in_sum(n, delta))
            bound = right0
            lane = f1
        else:
            row = add(i, delta)
            low = add_lt(lt, delta)
            bound = left0
            lane = f0
        pos = consecutive(row, high, lane, Z, low, bound)
        return H(pa(1, N), pos)
    first, second, third = before(i, li, False), before(j, lj, False), before(j, lj, True)
    p0 = hyp(loc(into(i), d))
    total = intro_all([(i, n)], get(inst(each, into(i), first), d, lambda ld, g: give(Bex(d, u, AND(Y.dy(d), p0.f)), d, ld, g)))
    pair1 = apply(many(one, (into(i), first), (d, ld), (h, lh)), p0, hyp(loc(into(i), h)))
    unique = intro_all([(i, n), (d, u), (h, u)], intros([p0.f, loc(into(i), h)], flip(pair1)))
    clashes = apply(many(distinct, (into(i), first), (into(j), second), (d, ld)), p0, hyp(loc(into(j), d)))

    def smaller(lt):
        lower = add_lt(twice_lt(add_lt(lt, delta)), f0)
        return absurd(lower, same_le(flip(clashes)), EQ(j, i))

    def larger(lt):
        lower = add_lt(twice_lt(add_lt(lt, delta)), f0)
        return absurd(lower, same_le(clashes), EQ(j, i))
    equal = tri(i, j, smaller, flip, larger)
    apart = intro_all([(i, n), (j, n), (d, u)], intros([p0.f, loc(into(j), d)], equal))
    shift0 = hyp(change(u, d, y, z))

    def use0(lh, data):
        def move(reverse):
            def getbit(lb, g):
                hit, pt = split(g)
                pos = D.data(lb)[0]
                dd = apply(many(one, (outof(j), third), (h, lh), (pos, lb)), proj(data, 1), hit)
                return rw(flip(dd), lambda t: bit(t, reverse), pt)
            good = get(hyp(control(j, reverse)), v, getbit)
            back = give(control(j, reverse), h, lh, pair(proj(data, 1), hyp(bit(h, reverse))))
            return equiv(control(j, reverse), bit(h, reverse), good, back)
        end = rw(hyp(EQ(h, d)), lambda t: loc(outof(j), t), proj(data, 1))
        false0 = apply(many(distinct, (into(i), first), (outof(j), third), (d, ld)), p0, end)
        never = separate(add(i, delta), j, f0, f1, left0, right0, diff)
        neq0 = prove_by_contra(EQ(h, d), false0, never)
        step = use(inst(shift0, h, lh), proj(data, 0))
        invariant = boole(iff(bit(h, y), bit(h, z)), [bit(h, y), bit(h, z), EQ(h, d)], step, neq0)
        return combine_iff(combine_iff(move(y), invariant), reflect(move(z)))
    stable = get(inst(each, outof(j), third), h, use0)
    fixed = intro_all([(i, n), (d, u), (y, u), (z, u), (j, n)], intros([p0.f, shift0.f], stable))
    claims = [total, unique, apart, fixed]
    assert [g.f for g in claims] == [changegraph(g, edit) for g in schedule()]
    return claims


def prove():
    return gens([n, u, delta, f0, f1], intros(inputs(), pack(*schedule0())))


if __name__ == '__main__':
    setup(sys.argv[1])
    W.finish(prove())
