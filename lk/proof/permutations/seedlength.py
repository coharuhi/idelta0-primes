"""One exact bit-position list for the entire first seed, at the paid size."""
from concatenate import *
import span
from price import rep, alphabet
from seedcost import power6
from actual import prod_bound


def prove():
    h, b, u, m = A.pars
    O, Z = W.O, W.Z
    J, N = vv(2846, 2)
    dN, jh, nb, ls = map(hyp, [Y.dy(N), LE(J, h), LT(N, b), seq(J, O, N)])
    frame = list(map(hyp, T.frame))
    params = list(A.pars)
    square = reuse.copy('square')
    tall = reuse.copy('tall')
    capacity = nb
    x = N
    dx = dN
    dyads = [dN]
    height = jh
    counts = [height]
    for k in range(23):
        hh, B, U, r = params
        old, base, dy, loc = frame
        pb = proj(dy, 0)
        step = lt_le(add_lt(old, hh), D.plus_l(r, le_le(weak_lt(old), D.factor(pb, r))))
        new = H(pa(3, r, mul(B, r)), step)
        expanded = split(apply(at(square, *params), *frame), 4)
        taller = apply(at(tall, hh, mul(B, B), mul(U, U), add(mul(B, r), r)), *expanded)
        frame = [new, *expanded[1:3], taller]
        params = [twice(hh), mul(B, B), span.up(U, 2), add(mul(B, r), r)]
        height = plus_bounds(height, height)
        counts.append(height)
        capacity = span.sq_strict(capacity, proj(dx, 0), pb)
        dx = use(at(use(at(product, x), dx), x), dx)
        dyads.append(dx)
        x = mul(x, x)

    def insert(n):
        later = counts[-1]
        a = pa(15, rep(J, n))
        for k in range(n, 23):
            a = le_le(a, D.in_sum(rep(J, k), rep(J, k)))
        return le_le(a, later)

    def atsize(v):
        cur = pa(15, span.up(N, v))
        for j in range(v, 23):
            cur = le_le(cur, D.factor(proj(dyads[j], 0), span.up(N, j)))
        return le_lt(cur, capacity)
    uc = span.up(N, 21)
    uc2 = span.up(N, 22)
    full = mul(uc, uc2)
    large = le_lt(prod_bound(D.factor(proj(dyads[21], 0), uc), pa(15, uc2)), capacity)
    doubled = use(at(use(at(product, uc), dyads[21]), uc2), dyads[22])
    rules = reuse.copy('concatenate')
    join = proj(at(rules, *params), 0)
    move = proj(at(rules, *A.pars), 1)
    first = apply(at(move, *params, J, N), *map(hyp, T.frame), *frame, dN, jh, insert(0), nb, atsize(0), ls)
    lists = [first]
    for k in range(22):
        n, y = rep(J, k), span.up(N, k)
        new = apply(at(join, n, n, y, y), *frame, dyads[k], dyads[k], lists[-1], lists[-1], insert(k + 1), atsize(k + 1))
        lists.append(new)
    t1, t2 = rep(J, 21), rep(J, 22)
    limit = le_le(plus_bounds(D.in_sum(t1, t1), pa(15, t2)), insert(23))
    raw = apply(at(join, t1, t2, uc, uc2), *frame, dyads[21], dyads[22], lists[21], lists[22], limit, large)
    eq = Y.one_l(J)

    def dbl(eq, k):
        r = rep(O, k)
        return trans(distribute_right(r, r, J), lift(eq, twice))
    for k in range(21):
        eq = dbl(eq, k)
    total = trans(distribute_right(rep(O, 21), rep(O, 22), J), P.both(eq, dbl(eq, 21), add))
    assert D.data(total)[0] == mul(alphabet(rep(O, 20)), J)

    def within(s):
        f = seq(s, O, full)
        for i, v in zip(A.pars, params):
            f = W.sub(f, i, v)
        return f
    ordered = rw(flip(total), within, raw)
    assert full == power6(span.up(N, 20))
    result = pack(*frame, doubled, D.left(flip(total), limit), large, ordered)
    return gens([*A.pars, J, N], intros([*T.frame, dN.f, jh.f, nb.f, ls.f], result))


if __name__ == '__main__':
    init(sys.argv[1])
    product = Y.products()
    W.finish(prove())
