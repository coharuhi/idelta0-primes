"""Intervals determined by adjacent prefix values are disjoint."""
from compressed import *
import compressed as C


def init1(path):
    global Z, O, h, B, U, m, K, n, Q, J, i, s, d, cap, total, pars, frame, layout, unique, pieces
    C.init(path)
    Z, O, K = W.Z, W.O, C.K
    h, B, U, m, n, Q, J, i, s, d = C.parameters
    cap, total = vv(2510, 2)
    pars = [h, B, U, m, n, Q, J, s, cap, total]
    j = V(2132)
    u, v = vv(1671, 2)
    x, y = vv(2135, 2)
    unique = W.A(j, Ball(u, cap, Ball(v, cap, chain(pref(j, u), pref(j, v), EQ(u, v)))))
    pieces = Ball(j, n, Bex(x, cap, Bex(y, cap, entry(j, x, y))))
    layout = conj(pref(Z, Z), unique, pieces)
    frame = [*C.frame[:6], LE(cap, B), LT(total, cap), layout]


def pref(k, x):
    return R(sums.address(2, [k]), x)


def exact(k, y):
    return W.sub(W.sub(S.exact(d), i, k), d, y)


def entry(k, x, y):
    return conj(pref(k, x), exact(k, y), LE(add(x, y), total), pref(suc(k), add(x, y)))


def prior(a, k, lx, ly, ax, ky, x, y):
    return apply(many(at(a, k), (x, lx), (y, ly)), ax, ky)


def prove():
    j, k, x, y, t, u, v, w, c, e = vv(2512, 10)
    _, one, all_ = split(hyp(layout), 3)
    small = hyp(LT(total, cap))
    x0, y0, j0 = hyp(LT(x, cap)), hyp(LT(y, cap)), hyp(LT(j, n))
    here = hyp(entry(j, x, y))
    start, law, lim, last = split(here, 4)
    end = add(x, y)

    def rowdata(k0):
        return Ball(t, cap, chain(LT(j, k0), pref(k0, t), LE(end, t)))

    def I(k0):
        return IF(LE(k0, n), rowdata(k0))

    def close(k0, p):
        return intro(LE(k0, n), intro_all([(t, cap)], intros([LT(j, k0), pref(k0, t)], p)))
    base = close(Z, absurd(hyp(LT(j, Z)), pa(5, j), LE(end, t)))
    step0 = hyp(LE(suc(k), n))
    kt = lt_le(at(D.gt, k), step0)
    before = use(hyp(I(k)), weak_lt(kt))
    bound = hyp(LT(j, suc(k)))
    new = hyp(pref(suc(k), t))
    lt = hyp(LT(t, cap))

    def moved(lu, lv, p):
        prev, _, room, nxt = split(p, 4)
        law = apply(inst(before, u, lu), hyp(LT(j, k)), prev)
        same = prior(one, suc(k), le_lt(room, small), lt, nxt, new, add(u, v), t)
        return le_le(law, right(same, D.in_sum(u, v)))
    old = wrap_ex(inst(all_, k, kt), [u, v], moved)
    eq = hyp(EQ(j, k))
    here0 = rw(eq, lambda z: pref(suc(z), end), last)
    out = same_le(prior(one, suc(k), le_lt(lim, small), lt, here0, new, end, t))
    after = close(suc(k), cases(use(at(D.last, j, k), bound), old, out))
    all_after = induction(k, I(k), base, after)
    extra = [j0, x0, y0, here]
    order = gens([j, x, y], intros([p.f for p in extra], all_after))
    k = V(2523)
    k0, lu, lv = hyp(LT(k, n)), hyp(LT(u, cap)), hyp(LT(v, cap))
    other = hyp(entry(k, u, v))
    start1, _, lim1, last1 = split(other, 4)
    xy, uv = map(hyp, [LT(c, y), LT(e, v)])
    meet = hyp(EQ(add(x, c), add(u, e)))
    goal = conj(EQ(j, k), EQ(x, u), EQ(y, v), EQ(c, e))

    def smaller(l):
        below = apply(inst(use(at(all_after, k), weak_lt(k0)), u, lu), l, start1)
        clash = lt_le(L(meet, D.add_l(x, xy)), below)
        return absurd(clash, D.in_sum(u, e), goal)

    def larger(l):
        earlier = apply(at(order, k, u, v), k0, lu, lv, other)
        below = apply(inst(use(at(earlier, j), weak_lt(j0)), x, x0), l, start)
        clash = lt_le(L(flip(meet), D.add_l(u, uv)), below)
        return absurd(clash, D.in_sum(x, c), goal)

    def equal(eq):
        a = prior(one, k, x0, lu, rw(eq, lambda z: pref(z, x), start), start1, x, u)
        b = prior(one, suc(k), le_lt(lim, small), le_lt(lim1, small),
                rw(eq, lambda z: pref(suc(z), end), last), last1, end, add(u, v))

        def drop(EQ0, left0, right0):
            return cancel_left(trans(lift(flip(a), lambda t: add(t, left0)), EQ0), left0, right0)
        return pack(eq, a, drop(b, y, v), drop(meet, c, e))
    same = tri(j, k, smaller, equal, larger)
    all_data = extra + [k0, lu, lv, other, xy, uv, meet]
    disjoint = gens([j, x, y, k, u, v, c, e], intros([p.f for p in all_data], same))
    return gens(pars, intros([small.f, layout], disjoint))


if __name__ == '__main__':
    init1(sys.argv[1])
    W.finish(prove())
