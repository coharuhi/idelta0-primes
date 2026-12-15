"""One block of m columns costs at most a factor of two in aggregate."""
from anchor import *
from locate import guards_of


def run():
    frame = list(map(V, [451, 452, 480, 500, 481, 482]))
    n, B, T, K, H = vs(1960, 5)
    params = frame + [n, B, T, K, H]
    m, base, limit, i, z, t, y, b, j, w = vs(2010, 10)
    Z, O = W.Z, W.O
    hs, rule = guards_of(at(reuse.copy('greedy'), *params))
    initial, advance = split(rule)
    pn = hyp(hs[16])
    pK = hyp(hs[20])
    credit = add(twice(n), n)
    pc = lt_trans(twice_pos(pn), add_pos_left(twice(n), pn))
    pm = hyp(LT(Z, m))
    wide = hyp(LE(mul(credit, twice(m)), B))
    # The predicate is the actual graph of the prefix total in greedy.lk.
    codes = V(1980)
    v0 = V(2025)
    idx = V(1981)
    amount = V(1985)

    def enter(f):
        return W.expr[-W.expr[-f][2]][2]
    node = -W.expr[enter(enter(enter(advance.f)))][1]
    assert W.expr[node][0] == 'S'

    def read(c, t, v):
        return W.sub(W.sub(W.sub(node, codes, c), idx, t), amount, v)

    def valid(t, r):
        return Bex(z, K, Bex(y, S.cap, AND(read(z, t, y), LE(y, r))))

    def step(v0, v1, pr):
        # If B >= 2m C then B v1 <= (B+C) v0 implies
        # 2m v1 <= (2m+1)v0. Keep everything nonnegative.
        def nondecreasing(h):
            # Add the slack product (B-2m C)(v1-v0) instead.
            mid = mul(credit, twice(m))

            def take(d, eq0):
                supplement = P.scale(d, h)
                aligned = rw(flip(eq0), lambda r: LE(mul(r, v1), mul(add(r, credit), v0)), pr)
                price = P.cancel(plus_bounds(aligned, supplement), mul(credit, mul(twice(m), v1)),
                              mul(credit, mul(suc(twice(m)), v0)), add(mul(d, v0), mul(d, v1)))
                return cancel_times(pc, price)
            return smooth.gap_le(mid, B, w, wide, take)

        def decreasing(h):
            return P.adjust(le_le(P.scale(twice(m), weak_lt(h)), D.in_sum(mul(twice(m), v0), v0)),
                             mul(twice(m), v1), mul(suc(twice(m)), v0))
        return by_cases(LE(v0, v1), nondecreasing, decreasing)

    def bound(t):
        return mul(add(m, t), limit)

    def active(t):
        return Bex(z, K, Bex(y, S.cap, AND(read(z, add(base, t), y), LE(mul(m, y), bound(t)))))

    def claim(t):
        return chain(LE(t, m), LE(add(base, t), H), active(t))

    def start(lz, ly, g):
        value, le0 = split(g)
        paid = P.adjust(P.scale(m, le0), mul(m, y), bound(Z))
        here = rw(flip(pa(1, base)), lambda a: read(z, a, y), value)
        return intro_exists(active(Z), [(z, lz), (y, ly)], pair(here, paid))
    begin = wrap_ex(hyp(valid(base, limit)), [z, y], start)
    zero = intros([LE(Z, m), LE(add(base, Z), H)], begin)
    lj = hyp(LE(suc(i), m))
    lh = hyp(LE(add(base, suc(i)), H))
    at_i = le_lt(pa(15, i), at(D.gt, i))
    short = lt_le(at_i, lj)
    hstep = lt_le(D.H(pa(2, base, i, O), at(D.gt, add(base, i))), lh)
    prior = apply(hyp(claim(i)), weak_lt(short), weak_lt(hstep))

    def extend(lz, ly, g):
        val, paid = split(g)
        choice = use(many(advance, (z, lz), (add(base, i), hstep), (y, ly)), val)

        def chosen(lt, lb, h0):
            next_, ratio = split(h0)
            gain = step(y, b, ratio)
            # (2m+1)(m+i) <= 2m(m+i+1) since i <= m.
            price = P.adjust(plus_bounds(pa(15, mul(twice(m), add(m, i))), D.plus_l(m, weak_lt(short))),
                          mul(suc(twice(m)), add(m, i)), mul(twice(m), add(m, suc(i))))
            a0 = P.adjust(P.scale(m, gain), mul(twice(m), mul(m, b)), mul(suc(twice(m)), mul(m, y)))
            a1 = P.scale(suc(twice(m)), paid)
            a2 = P.adjust(P.scale(limit, price), mul(suc(twice(m)), bound(i)), mul(twice(m), bound(suc(i))))
            usable = cancel_times(twice_pos(pm), le_le(le_le(a0, a1), a2))
            new = rw(pa(2, base, i, O), lambda a: read(t, a, b), next_)
            return intro_exists(active(suc(i)), [(t, lt), (b, lb)], pair(new, usable))
        return wrap_ex(choice, [t, b], chosen)
    inc = intros([lj.f, lh.f], wrap_ex(prior, [z, y], extend))
    all0 = induction(i, claim(i), zero, inc)
    small = hyp(LE(j, m))
    room = hyp(LE(add(base, j), H))
    goal = valid(add(base, j), twice(limit))

    def final(lz, ly, done):
        a, bound0 = split(done)
        extra = P.adjust(P.scale(limit, D.plus_l(m, small)), bound(j), mul(m, twice(limit)))
        return intro_exists(goal, [(z, lz), (y, ly)], pair(a, cancel_times(pm, le_le(bound0, extra))))
    last = wrap_ex(apply(at(all0, j), small, room), [z, y], final)
    block = gens([base, limit, j], intros([small.f, room.f, valid(base, limit)], last))

    def init_mass(lg, g):
        data, e = split(g)
        return intro_exists(valid(Z, n), [(Z, pK), (v0, lg)], pair(data, same_le(e)))
    origin = get(initial, v0, init_mass)
    return gens([*params, m], intros([*hs, pm.f, wide.f], pair(origin, block)))


if __name__ == '__main__':
    init(sys.argv[1])
    smooth.Z, smooth.O = W.Z, W.O
    W.finish(run())
