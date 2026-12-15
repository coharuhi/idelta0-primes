"""One numerator formula for all intervals, with local error at most a unit."""
from anchor import *
from rounded import floor_
import sys


def tree():
    N, c, k, l, a, u, v, w, p, q, t = vs(2260, 11)
    S.limits[k] = N
    home = Actual({'predicate': lambda z: R(z, W.Z)}, wide_sum=True)
    bit = atom('predicate', 1)
    mass = Scan('prefix', k, [], bit(k))
    Z, O, V = W.Z, W.O, home.B
    tab = mass.table
    exists, unique, leaf, join = split(at(reuse.copy('rounded'), c), 4)

    def read(s, y):
        return tab.graph([s], y)

    def reliable(i, y):
        return (hyp(LT(y, V)), hyp(read(i, y)))

    def position(l, a, v):
        return Ball(p, V, IF(read(l, p), Ball(q, V, IF(read(add(l, a), q), floor_(c, p, q, a, v)))))

    def usevalue(l, a, v, p, q, lp, lq, pp, pq, f):
        return use(inst(use(inst(f, p, lp), pp), q, lq), pq)

    def encode(l, a, v, p0, q0, lp, lq, pp, pq, g):
        t1 = flip_table(tab, [l], p, p0, reliable(l, p), (lp, pp))
        t2 = flip_table(tab, [add(l, a)], q, q0, reliable(add(l, a), q), (lq, pq))
        raw = rw(flip(t2), lambda r: floor_(c, p0, r, a, v), g)
        raw = rw(flip(t1), lambda r: floor_(c, r, q, a, v), raw)
        return intro_all([(p, V)], intro(read(l, p), intro_all([(q, V)], intro(read(add(l, a), q), raw))))

    def obtain(i, v, fn):
        return get(at(home.totals[tab], i), v, fn)

    def measure(x):
        return implies(LE(add(l, x), N), both(le(mass(l), mass(add(l, x))), le(mass(add(l, x)), mass(l) + num(x))))

    def base(e):
        v = e(mass(add(l, Z)))
        y = e(mass(l))
        lv, g = e.proof(mass(add(l, Z)))
        f = rw(pa(1, l), lambda z: read(z, v), g)
        eq0 = flip_table(tab, [l], v, y, (lv, f), e.proof(mass(l)))
        return intro(LE(add(l, Z), N), pair(same_le(flip(eq0)), same_le(trans(eq0, flip(pa(1, y))))))

    def step(e, old):
        h = hyp(LE(add(l, suc(k)), N))
        ix = add(l, k)
        ok = lt_le(H(pa(2, l, k, O), at(D.gt, ix)), h)
        prev, limit = split(use(old, weak_lt(ok)))
        e.bound(ix, N, ok)
        # Compare prefix(l+(k+1)) with the computed successor.
        nxt = mass(add(l, suc(k)))
        lx, tag = e.proof(nxt)
        at0 = rw(flip(pa(2, l, k, O)), lambda z: read(z, e(nxt)), tag)
        same = flip_table(tab, [suc(ix)], e(nxt), e(mass(suc(ix))), (lx, at0), e.proof(mass(suc(ix))))
        change = trans(same, mass.step.use(e, {k: ix}))
        lower = le_le(prev, right(flip(change), D.in_sum(e(mass(ix)), e(bit(ix)))))
        ceiling = plus_bounds(limit, upper(bit(ix), e))
        result = P.adjust(ceiling, add(e(mass(ix)), e(bit(ix))), add(e(mass(l)), suc(k)))
        return intro(h.f, pair(lower, left(flip(change), result)))
    lengths = rolling([], k, N, measure(k), base, step)
    general = gen(l, lengths.pr)
    s0, t0 = vs(2272, 2)
    legal = hyp(LE(add(l, a), N))
    pa0 = hyp(LT(Z, a))

    def count(ls, f):
        def difference(lt, g):
            bound = le_le(right(pa(3, a, l), D.in_sum(a, l)), legal)
            interval = inst(at(general, l), a, D.bounded_succ(bound))
            facts = use(inst(use(inst(interval, s0, ls), f), t0, lt), g)
            lower, high = split(use(facts, legal))
            success = apply(at(exists, s0, t0, a), pa0, lower, high)
            target = Bex(u, suc(c), position(l, a, u))

            def finish(lu, rate):
                return give(target, u, lu, encode(l, a, u, s0, t0, ls, lt, f, g, rate))
            return get(success, u, finish)
        return obtain(add(l, a), t0, difference)
    availability = gens([l, a], intros([pa0.f, legal.f], obtain(l, s0, count)))

    def determine(lp, f):
        def calc(lq, g):
            def get0(y):
                return usevalue(l, a, y, p, q, lp, lq, f, g, hyp(position(l, a, y)))
            return apply(at(unique, p, q, a, u, v), pa0, get0(u), get0(v))
        return obtain(add(l, a), q, calc)
    functional = gens([l, a, u, v], intros([pa0.f, position(l, a, u), position(l, a, v)], obtain(l, p, determine)))

    def single(env):
        change = mass.step.use(env, {k: l})
        answer = R(l, Z)

        def evaluate(flag):
            i = O if flag.f == answer else Z
            eq1 = lift(value(env, bit(l), flag), lambda z: add(s0, z))
            shift = trans(change, eq1)
            pre = proj(at(leaf, s0), 1 if i == O else 0)
            price = rw(flip(shift), lambda z: floor_(c, s0, z, O, mul(c, i)), pre)
            target = c if i == O else Z
            price = rw(P.identity_eq(mul(c, i), target), lambda z: floor_(c, s0, t0, O, z), price)
            return encode(l, O, target, s0, t0, *[a[0] for a in (env.proof(mass(l)), env.proof(mass(suc(l))))],
                     env.proof(mass(l))[1], env.proof(mass(suc(l)))[1], price)
        return pair(intro(answer, evaluate(hyp(answer))), intro(-answer, evaluate(hyp(-answer))))
    env = Env([(l, N)], [(mass(l), s0), (mass(suc(l)), t0)])
    unit = env.finish(single(env))
    unit = get(at(home.totals[tab], l), s0, lambda ls, f: get(at(home.totals[tab], suc(l)), t0,
                    lambda lt, g: cut(ls, cut(f, cut(lt, cut(g, unit))))))
    unit = intro_all([(l, N)], unit)
    l2 = add(l, a)
    end = add(l, twice(a))

    def near(lp, f):
        def mid(lt, g):
            def far(lq, h):
                left = usevalue(l, a, u, p, t, lp, lt, f, g, hyp(position(l, a, u)))
                q2 = rw(flip(pa(2, l, a, a)), lambda z: read(z, q), h)
                right = usevalue(l2, a, v, t, q, lt, lq, g, q2, hyp(position(l2, a, v)))
                parent = usevalue(l, twice(a), w, p, q, lp, lq, f, h, hyp(position(l, twice(a), w)))
                return apply(at(join, p, t, q, a, u, v, w), pa0, left, right, parent)
            return obtain(end, q, far)
        return obtain(l2, t, mid)
    together = gens([l, a, u, v, w], intros([pa0.f, position(l, a, u), position(l2, a, v),
                 position(l, twice(a), w)], obtain(l, p, near)))
    return close([N, c], pack(availability, functional, unit, together))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(tree())
