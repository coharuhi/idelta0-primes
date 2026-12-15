"""Find a cancelling bit for each pair of distinct shifted terms, including a common control."""
from shifted_sign import *
import shifted_sign as Sig
from advance import or1, or2


def start_pairs(path):
    boot0(path)
    global u, fee, root, Z, O, height, C, cap, m0, m1
    u, fee, root, Z, O = Sig.u, Sig.fee, Sig.root, W.Z, W.O
    height, C = vv(3764, 2)
    cap = suc(C)
    m0, m1 = vv(3766, 5), vv(3771, 5)


def sub(f, xs, ys):
    for x, y in zip(xs, ys):
        f = W.sub(f, x, y)
    return f


def expr(w, y, a, b):
    num, d, l, r, i = w
    return sub(Sig.term(i, y, a, b), [Sig.n, Sig.delta, Sig.f0, Sig.f1], [num, d, l, r])


def control0(w):
    return addr(w[4], w[3])


def top(w):
    return add(w[4], w[1])


def dest(w):
    return addr(top(w), w[2])


def replace(f, source, result):
    @cache
    def visit(f):
        if f < 0:
            return -visit(-f)
        if f == source:
            return result
        op, *fields = W.expr[f]
        return f if op == 'v' else W.syntax(op, *map(visit, fields))
    return visit(f)


def evidence(w, shared):
    num, d, l, r, i = w
    equal = hyp(EQ(add(num, d), height))
    position = at(shared, num, u, d, l, r, cap, fee, root)
    position = rw(equal, lambda t: replace(position.f, twice(add(num, d)), twice(t)), position)
    hs, values = elims(position, 12)
    complement = hyp(EQ(add(l, r), O))
    li = hyp(LT(i, num))
    log = split(inst(values, i, li), 6)
    return hs, log, [equal.f, complement.f, li.f]


def unique_lane(m0, m1, eq0, terms):
    x, y = m0[4], m1[4]
    b, c = m0[3], m1[3]
    ge0, ge1 = [hyp(fields[0][2]) for fields in terms]

    def earlier(lt):
        return absurd(consecutive(x, y, b, c, lt, ge0), same_le(flip(eq0)), EQ(b, c))

    def later(lt):
        return absurd(consecutive(y, x, c, b, lt, ge1), same_le(eq0), EQ(b, c))

    def same(eq):
        return cancel_left(rw(flip(eq), lambda t: EQ(addr(x, b), addr(t, c)), eq0), b, c)
    equal = tri(x, y, earlier, same, later)
    f0, f1 = m0[2], m1[2]
    first, second = [hyp(fields[2][1]) for fields in terms]
    total = combine(pa(3, b, f0), first, flip(second), pa(3, f1, c), lift(flip(equal), lambda s: add(s, f1)))
    return cancel_left(total, f0, f1)


def smaller(w, q0, terms, when):
    # The bit positions are below twice the common height.
    n, d, l, r, i = w
    hs, signs, guards = terms
    li = hyp(guards[-1])
    fit = hyp(guards[0])
    if when == 'source':
        lt = lt_le(li, right(fit, D.in_sum(n, d)))
        res = consecutive(i, height, r, Z, lt, hyp(hs[2]))
    else:
        res = consecutive(add(i, d), height, l, Z, H(fit, add_lt(li, d)), hyp(hs[1]))
    return H(pa(1, twice(height)), res)


def prove():
    host = reuse.copy('shifted_sign')
    terms = [evidence(w, host) for w in [m0, m1]]
    (hs0, s0, p0), (hs1, s1, p1) = terms
    assert hs0[4:7] == hs1[4:7] and hs0[8:] == hs1[8:]
    common = [hs0[0], *hs0[4:7], *hs0[8:]]

    def guards(hs, ps):
        return [*hs[1:4], hs[7], *ps]
    pre = [*common, *guards(hs0, p0), *guards(hs1, p1)]
    a0, a1 = control0(m0), control0(m1)
    b0, b1 = top(m0), top(m1)
    distinct = hyp(-AND(EQ(a0, a1), EQ(b0, b1)))
    y, z, p, q, a, b = vv(3692, 6)
    M = V(3704)

    def preconditions(log, w):
        def available(lp, lq, g):
            goal = Bex(p, cap, Bex(q, cap, expr(w, y, p, q)))
            return intro_exists(goal, [(p, lp), (q, lq)], g)
        ly = hyp(LT(y, u))
        ready = intro_all([(y, u)], wrap_ex(inst(log[0], y, ly), [p, q], available))
        args = [(y, u), (p, cap), (q, cap), (a, cap), (b, cap)]
        one = intro_all(args, many(log[1], *[(k, hyp(LT(k, b))) for k, b in args]))
        return [ready, one]
    bounds = [*preconditions(s0, m0), *preconditions(s1, m1)]
    supply = hyp(common[1])

    def pick(position, lt, first, second, odd0):
        def found(lm, record):
            dy, hit = split(record)
            mask = hyp(change(u, M, y, z))
            near = give(neighbor(position, y, z), M, lm, pair(hit, mask))
            bs = [(y, u), (z, u), (p, cap), (q, cap)]

            def condition(data):
                case = many(data, *[(v, hyp(LT(v, t))) for v, t in bs])
                return intro_all(bs, intro(mask.f, use(case, near)))

            def sign(m, odd):
                result = expr(m, z, q, p) if odd else expr(m, z, p, q)
                return every(bs, [mask.f, expr(m, y, p, q)], result)
            goal = OR(AND(sign(m0, True), sign(m1, False)), AND(sign(m0, False), sign(m1, True)))
            joined = pair(condition(first), condition(second))
            if odd0:
                res = or1(joined, W.expr[goal][2])
            else:
                res = or2(W.expr[goal][1], joined)
            return give(Bex(M, u, res.f), M, lm, res)
        return get(inst(supply, position, lt), M, found)

    def source0(lt):
        return pick(a0, smaller(m0, a0, terms[0], 'source'), s0[3], inst(s1[4], a0, lt), True)

    def source1(lt):
        return pick(a1, smaller(m1, a1, terms[1], 'source'), inst(s0[4], a1, lt), s1[3], False)

    def tie(same):
        lanes = unique_lane(m0, m1, same, terms)

        def one(lt):
            stable = inst(s1[5], b0, lt)
            moved = rw(flip(lanes), lambda f: sub(Sig.path(m1[4], addr(b0, f), False),
                         [Sig.n, Sig.delta, Sig.f0, Sig.f1, Sig.cap], [*m1[:4], cap]), stable)
            return pick(dest(m0), smaller(m0, b0, terms[0], 'dest'), s0[2], moved, True)

        def other(lt):
            stable = inst(s0[5], b1, lt)
            moved = rw(lanes, lambda f: sub(Sig.path(m0[4], addr(b1, f), False),
                         [Sig.n, Sig.delta, Sig.f0, Sig.f1, Sig.cap], [*m0[:4], cap]), stable)
            return pick(dest(m1), smaller(m1, b1, terms[1], 'dest'), moved, s1[2], False)
        left = one(hyp(LT(b0, b1)))
        center = absurd(pair(same, hyp(EQ(b0, b1))), distinct, left.f)
        return tri(b0, b1, lambda _: left, lambda _: center, other)
    cancellation = tri(a0, a1, source0, tie, source1)
    return gens([height, u, C, fee, root, *m0, *m1], intros(pre, pack(*bounds, intro(distinct.f, cancellation))))


if __name__ == '__main__':
    start_pairs(sys.argv[1])
    W.finish(prove())
