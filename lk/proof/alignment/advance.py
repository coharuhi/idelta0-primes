"""Combine certified stretches of doublings. All index and value binders bounded."""
from doublinglist import *
import doublinglist as A, reuse


def or1(a, b):
    return Fact(OR(a.f, b), a.ctx, line('or', line('w', a.n, b), a.f, b))


def or2(a, b):
    return Fact(OR(a, b.f), b.ctx, line('or', line('w', b.n, a), a, b.f))


def init1(path):
    global Z, O, h, B, U, m, K, pars, n, N, i, z, j, v, one, advance, require
    A.init0(path)
    Z, O, h, B, U, m, K, pars = A.Z, A.O, A.h, A.B, A.U, A.m, A.K, A.pars
    n, N, i, z, j, v = vv(2340, 6)
    require = [*T.frame, LT(Z, n), Y.dy(N), LT(mul(n, N), B)]
    one, advance = split(apply(at(reuse.copy('doublinglist'), *pars, n, N), *map(hyp, require)))
    assert one.f == point(Z, O)


def point(t, a):
    k, r = vv(2323, 2)
    return Bex(k, suc(t), Bex(r, suc(N),
        conj(Y.dy(r), LE(r, N), seq(k, n, mul(n, r)), OR(EQ(r, N), LE(a, r)))))


def step(t, u):
    return Ball(i, suc(h), Ball(z, suc(N), chain(LE(add(i, t), h), point(i, z), point(add(i, t), mul(z, u)))))


def assumptions(t):
    return hyp(LE(add(i, t), h)), hyp(point(i, z))


def close(t, res):
    return intro_all([(i, suc(h)), (z, suc(N))], intros([a.f for a in assumptions(t)], res))


def easier(t, a, b, pr, le):
    j, v = vv(2353, 2)

    def take(lj, lv, data):
        pv, sm, ls, why = split(data, 4)
        l = hyp(EQ(v, N))
        r = hyp(LE(a, v))
        new = cases(why, or1(l, LE(b, v)), or2(l.f, le_le(le, r)))
        return intro_exists(point(t, b), [(j, lj), (v, lv)], pack(pv, sm, ls, new))
    return wrap_ex(pr, [j, v], take)


def start():
    _, p = assumptions(Z)
    q = rw(flip(pa(1, i)), lambda t: point(t, z), p)
    return close(Z, rw(flip(pa(10, z)), lambda u: point(add(i, Z), u), q))


def next_step(t, u, prior):
    lim, p = assumptions(suc(t))
    l = L(flip(pa(2, i, t, O)), D.bounded_succ(lim))
    tall = use(at(D.pred, add(i, t), h), l)
    prev = apply(many(prior, (i, hyp(LT(i, suc(h)))), (z, hyp(LT(z, suc(N))))), weak_lt(tall), p)
    out = apply(at(advance, add(i, t), mul(z, u)), tall, prev)
    out = rw(pa(2, i, t, O), lambda d: point(d, twice(mul(z, u))), out)
    return rw(flip(pa(14, z, u, u)), lambda w: point(add(i, suc(t)), w), out)


def linear():
    t = V(2350)
    # From t+1 get 2(t+1), enough for t+2.
    grow = next_step(t, suc(t), hyp(step(t, suc(t))))
    le = D.plus_l(suc(t), use(pa(7, suc(t)), at(D.zgt, t)))
    result = easier(add(i, suc(t)), mul(z, twice(suc(t))), mul(z, suc(suc(t))), grow, P.scale(z, le))
    return induction(t, step(t, suc(t)), rw(flip(Y.zero_l(O)), lambda x: step(Z, x), start()), close(suc(t), result))


def compose():
    t, u = vv(2351, 2)
    prior = hyp(step(t, u))
    lim, p = assumptions(twice(t))
    length = left(flip(pa(2, i, t, t)), lim)
    mid = add(i, t)
    finish = add(mid, t)
    under = le_le(D.in_sum(mid, t), length)
    prev = apply(many(prior, (i, hyp(LT(i, suc(h)))), (z, hyp(LT(z, suc(N))))), under, p)

    def take(lj, lv, data):
        dv, sm, ls, why = split(data, 4)

        def done(e):
            lj2 = lt_le(lj, D.add_r(D.in_sum(mid, t), O))
            return intro_exists(point(finish, mul(mul(z, u), u)), [(j, lj2), (v, lv)],
                      pack(dv, sm, ls, or1(e, LE(mul(mul(z, u), u), v))))

        def resume(le):
            # Restart at the actual value at the end of the shorter list.
            here = intro_exists(point(mid, v), [(j, lj), (v, lv)],
                     pack(dv, sm, ls, or2(EQ(v, N), pa(15, v))))
            after = apply(many(prior, (mid, D.bounded_succ(under)), (v, lv)), length, here)
            smaller = right(pa(12, u, v), left(pa(12, u, mul(z, u)), P.scale(u, le)))
            return easier(finish, mul(v, u), mul(mul(z, u), u), after, smaller)
        return cases(why, done(hyp(EQ(v, N))), resume(hyp(LE(mul(z, u), v))))
    out = wrap_ex(prev, [j, v], take)
    out = rw(pa(2, i, t, t), lambda r: point(r, mul(mul(z, u), u)), out)
    out = rw(pa(11, z, u, u), lambda r: point(add(i, twice(t)), r), out)
    return gens([t, u], intro(prior.f, close(twice(t), out)))


def finish():
    t, u = vv(2351, 2)
    p = hyp(step(t, u))
    lt = hyp(LE(t, h))
    le = hyp(LE(N, u))
    at0 = apply(many(p, (Z, at(D.zgt, h)), (O, D.bounded_succ(use(pa(7, N), proj(hyp(Y.dy(N)), 0))))),
              left(flip(Y.zero_l(t)), lt), one)
    at0 = rw(Y.zero_l(t), lambda x: point(x, mul(O, u)), at0)
    at0 = rw(Y.one_l(u), lambda x: point(t, x), at0)
    goal = Bex(j, suc(t), seq(j, n, mul(n, N)))

    def take(lj, lv, data):
        dv, sm, ls, why = split(data, 4)
        eq = hyp(EQ(v, N))
        end = cases(why, eq, D.anti(sm, le_le(le, hyp(LE(u, v)))))
        return give(goal, j, lj, rw(end, lambda x: seq(j, n, mul(n, x)), ls))
    return gens([t, u], intros([p.f, lt.f, le.f], wrap_ex(at0, [j, v], take)))


def prove():
    t, u = vv(2351, 2)
    s = hyp(step(t, u))
    inc = gens([t, u], intro(s.f, close(suc(t), next_step(t, u, s))))
    return gens([*pars, n, N], intros(require, pack(start(), inc, linear(), compose(), finish())))


if __name__ == '__main__':
    init1(sys.argv[1])
    W.finish(prove())
