"""A flat sum over q*n tests, regrouped into n consecutive blocks of q."""
from anchor import *


def lookup(e, scan, eq0):
    a, b = D.data(eq0)
    x, y = scan(a), scan(b)
    if a == b:
        return refl(e(x))
    lx, data = e.proof(x)
    tab = scan.table
    moved = rw(eq0, lambda t: tab.graph([t], e(x)), data)
    return flip_table(tab, [b], e(x), e(y), (lx, moved), e.proof(y))


def point(q, j, t):
    return add(mul(q, j), t)


def position(q, j, t, pq, lj, lt):
    n = D.data(lj)[1]
    sub = H(flip(D.succmul(q, j)), D.add_l(mul(q, j), lt))
    return lt_le(sub, D.times_l(pq, D.discard(j, n, lj)))


def merge_blocks(flat, block, total, pq):
    i, t, j = flat.i, block.i, total.i
    q, n = S.limits[t], S.limits[j]
    start = mul(q, j)

    def before(e):
        move = lookup(e, flat, pa(1, start))
        zero = block.zero.use(e)
        return combine(move, flip(pa(1, e(flat(start)))), lift(flip(zero), lambda v: add(e(flat(start)), v)))

    def advance(e, old):
        z = point(q, j, t)
        e.bound(z, mul(q, n), position(q, j, t, pq, e.bound(j, n), e.bound(t, q)))
        nxt = flat.step.use(e, {i: z})
        move = lookup(e, flat, flip(pa(2, start, t, W.O)))
        trans1 = eqop(old, refl(e(block.weight)), add)
        return combine(move, nxt, trans1, pa(2, e(flat(start)), e(block(t)), e(block.weight)),
                       lift(flip(block.step.use(e)), lambda v: add(e(flat(start)), v)))
    stmt = eq(flat(point(q, j, t)), flat(start) + block(t))
    each = at_end(rolling([j], t, q, stmt, before, advance), t, q)

    def zero(e):
        return combine(lookup(e, flat, pa(9, q)), flat.zero.use(e), flip(total.zero.use(e)))

    def step(e, old):
        return combine(lookup(e, flat, D.succmul(q, j)), each.use(e), eqop(old, refl(e(block())), add),
                       flip(total.step.use(e)))
    return at_end(rolling([], j, n, eq(flat(start), total(j)), zero, step), j, n)

# An injective relation has at most one hit per target.
def sparse(axes, scan, pred, unique):
    t = scan.i
    q = S.limits[t]
    u = V(1919)

    def hit(b):
        return Bex(u, b, pred(u))

    def goal(t):
        return both(le(scan(t), W.O), implies(-hit(t), eq(scan(t), W.Z)))

    def start(e):
        first = scan.zero.use(e)
        return pair(left(flip(first), pa(5, W.O)), intro(-hit(W.Z), first))

    def advance(e, old):
        upper0, zero0 = split(old)
        delta = scan.step.use(e)
        lt = e.bound(t, q)

        def new(event):
            def prior(lu, data):
                same = unique(e, u, lt_trans(lu, lt), t, lt, data, event)
                return L(same, lu)
            no = prove_by_contra(hit(t), get(hyp(hit(t)), u, prior), pa(15, t))
            now = combine(delta, eqop(use(zero0, no), value(e, scan.weight, event), add), smooth.zero_l(W.O))
            current = give(hit(suc(t)), t, at(D.gt, t), event)
            empty = absurd(current, hyp(-current.f), EQ(e(scan(suc(t))), W.Z))
            return pair(left(flip(now), pa(15, W.O)), intro(-current.f, empty))

        def old0(miss):
            eqn = combine(delta, lift(value(e, scan.weight, miss), lambda w: add(e(scan(t)), w)), pa(1, e(scan(t))))
            past = get(hyp(hit(t)), u, lambda l, d: give(hit(suc(t)), u, lt_trans(l, at(D.gt, t)), d))
            no = prove_by_contra(hit(t), past, hyp(-hit(suc(t))))
            return pair(left(flip(eqn), upper0), intro(-hit(suc(t)), trans(eqn, use(zero0, no))))
        return by_cases(pred(t), new, old0)
    result = at_end(rolling(axes, t, q, goal(t), start, advance), t, q)
    return prove(axes, le(scan(), W.O), lambda e: proj(result.use(e), 0))


def build():
    n, q, c, d, i, j, t, k, l, r, s = vs(1210, 11)
    tests = mul(q, n)
    S.limits.update({i: tests, j: n, t: q, k: c, l: suc(c)})

    def flag(j):
        return tagged(43, j)

    def yes(i):
        return tagged(40, i)

    def also(i):
        return tagged(41, i)

    def tie(j, t, k):
        return tagged(42, j, t, k)

    def edge(j, t, k):
        return AND(-flag(j), tie(j, t, k))

    def equal(i):
        return AND(IF(yes(i), also(i)), IF(also(i), yes(i)))
    home = Actual({'x': yes, 'y': also, 'nx': lambda i: -yes(i), 'ny': lambda i: -also(i),
                 'flag': flag, 'link': edge})
    # The result uses exactly the binders in the selection and root proofs.
    home.binder = lambda t: {'pair': 28, 'count': 27}.get(t.name, t.tag)
    X, Y, P0, Q0, A0 = [atom(name, 1) for name in ['x', 'y', 'nx', 'ny', 'flag']]
    R0 = atom('link', 3)
    pq = assume('positive field size', LT(W.Z, q))
    half = assume('two halves', EQ(twice(c), q))
    ck = assume('half fits', LE(c, q))

    def same(i):
        return X(i) * Y(i) + P0(i) * Q0(i)
    flat = Scan('pair', i, [], same(i))
    u = point(q, j, t)
    chunk = Scan('block', t, [j], same(u))
    grouped = Scan('grouped', j, [], chunk())
    flags = Scan('count', j, [], A0(j))
    lookup0 = R0(j, t, k)
    per_k = Scan('sources', t, [j, k], lookup0)
    per_t = Scan('targets', k, [j, t], lookup0)
    total_t = Scan('mass t', t, [j], per_t())
    total_k = Scan('mass k', k, [j], per_k())
    rect = Scan('partial', t, [j, l], per_t(l))
    swap = switch([j], t, k, per_k, total_k, per_t, total_t, rect, l)
    blocks = merge_blocks(flat, chunk, grouped, pq)

    def reach(j, t):
        return Bex(V(1919), c, edge(j, t, V(1919)))
    onto = assume('send an equal test', Ball(j, n, Ball(t, q, chain(-flag(j), equal(u), reach(j, t)))))
    unique = assume('at most one source', Ball(j, n, Ball(k, c, Ball(t, q, Ball(r, q, chain(
                        edge(j, t, k), edge(j, r, k), EQ(t, r)))))))
    cap = assume('few flagged columns', Ball(V(2600), home.B, IF(flags.table.graph([n], V(2600)), LE(V(2600), d))))

    def unique0(e, a, la, b, lb, one, two):
        return apply(many(unique, (j, e.bound(j, n)), (k, e.bound(k, c)), (a, la), (b, lb)), one, two)
    limited = sparse([j, k], per_k, lambda t: edge(j, t, k), unique0)
    mass = integrate(limited, k, [total_k])
    # Each matching test must have a target unless the entire column was charged.
    def exists(t0):
        return Bex(V(574), t0, edge(j, t, V(574)))

    def emit(e, a, data, eq0):
        return rw(eq0, lambda x: edge(j, t, x), data)
    mark = dominates(per_t, [j, t], k, exists, emit)

    def pointwise(e):
        def step(a, b):
            first = eqop(value(e, X(u), a), value(e, Y(u), b), mul)

            def negate(p, f):
                if p.f == -f:
                    return p
                return prove_by_contra(-f, p, hyp(-f))
            second = eqop(value(e, P0(u), a), value(e, Q0(u), b), mul)
            total = eqop(first, second, add)
            plus = per_t() + A0(j)
            if (a.f == yes(u)) != (b.f == also(u)):
                return left(flip(as_eq(total, e(same(u)), W.Z)), pa(5, e(plus)))
            if a.f == yes(u):
                ok = pair(intro(a.f, b), intro(b.f, a))
            else:
                ok = pair(intro(-a.f, absurd(a, hyp(-a.f), -b.f)), intro(-b.f, absurd(b, hyp(-b.f), -a.f)))

            def flagged(h):
                extra = right(pa(3, e(A0(j)), e(per_t())), D.in_sum(e(A0(j)), e(per_t())))
                return left(value(e, A0(j), h), extra)

            def sent(h):
                target = apply(many(onto, (j, e.bound(j, n)), (t, e.bound(t, q))), h, ok)
                hit = get(target, s, lambda l, p: give(exists(c), s, l, p))
                low = use(pa(7, e(per_t())), use(mark.use(e), hit))
                return le_le(low, D.in_sum(e(per_t()), e(A0(j))))
            return left(flip(as_eq(total, e(same(u)), W.O)), by_cases(flag(j), flagged, sent))

        def test(a):
            return by_cases(also(u), lambda b: step(a, b), lambda b: step(a, b))
        return by_cases(yes(u), test, test)
    low = integrate(prove([j, t], le(chunk.weight, per_t() + A0(j)), pointwise), t, [chunk, total_t])
    # Also need the direct one-per-test estimate for a flagged column.
    def trivial(e):
        f = bound = lambda term: upper(term, e)
        u1 = right(trans(pa(12, W.O, e(Y(u))), pa(10, e(Y(u)))), prod_bound(f(X(u)), pa(15, e(Y(u)))))
        u2 = right(trans(pa(12, W.O, e(Q0(u))), pa(10, e(Q0(u)))), prod_bound(f(P0(u)), pa(15, e(Q0(u)))))

        def unit(p):
            k0 = eqop(value(e, Y(u), p), value(e, Q0(u), p), add)
            return as_eq(k0, e(Y(u) + Q0(u)), W.O)
        return right(by_cases(also(u), unit, unit), plus_bounds(u1, u2))
    high = integrate(prove([j, t], le(chunk.weight, W.O), trivial), t, [chunk])
    price = num(q) + num(q) * A0(j)

    def combine_(e):
        def yes0(p):
            one = right(pa(10, q), high.use(e))
            dest = lift(value(e, A0(j), p), lambda a: add(q, mul(q, a)))
            return right(flip(as_eq(dest, e(price), twice(q))), plus_bounds(one, one))

        def no0(p):
            u0 = right(pa(10, c), mass.use(e))
            big = left(flip(swap.use(e)), u0)
            cp = right(lift(value(e, A0(j), p), lambda a: add(e(total_t()), mul(q, a))), low.use(e))
            active = le_le(P.adjust(cp, e(chunk()), e(total_t())), big)
            dest = lift(value(e, A0(j), p), lambda a: add(q, mul(q, a)))
            return right(flip(as_eq(dest, e(price), q)), right(half, plus_bounds(active, active)))
        return by_cases(flag(j), yes0, no0)
    cost0 = integrate(prove([j], le(chunk() + chunk(), price), combine_), j, [grouped, flags])

    def final(e):
        same = blocks.use(e)
        f = flags()
        l, data = e.proof(f)
        small = use(inst(cap, e(f), l), data)
        width = plus_bounds(pa(15, mul(n, q)), P.scale(q, small))
        priced = le_le(cost0.use(e), width)
        return P.adjust(left(flip(lift(same, twice)), priced), twice(e(flat())), add(tests, mul(q, d)))
    conclusion = prove([], le(flat() + flat(), num(tests) + num(mul(q, d))), final)
    return close([n, q, c, d], conclusion.pr)


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(build())
