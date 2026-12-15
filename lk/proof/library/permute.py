"""Reindex a short sum along a given bijection. All prefix sums are constructed."""
from anchor import *
from row import many


def one_hot(n, f):
    a, b, d = vs(2126, 3)
    return AND(Ball(a, n, Bex(b, n, f(a, b))),
               Ball(a, n, Ball(b, n, Ball(d, n, chain(f(a, b), f(a, d), EQ(b, d))))))


def perm(n, f):
    return AND(one_hot(n, f), one_hot(n, lambda x, y: f(y, x)))


def axis(name, index, other, entries, f, one):
    # For a fixed 'other', follow the prefix as it passes the unique hit.
    n = S.limits[index]
    scan = Scan(name, index, [other], entries)
    a = V(2124)
    present, single = split(one)
    lo = hyp(LT(a, n))
    flag = hyp(f(other, a))

    def goal(i):
        return both(implies(LT(a, i), eq(scan(i), W.O)), implies(LE(i, a), eq(scan(i), W.Z)))

    def start(e):
        zero = scan.zero.use(e)
        return pair(intro(LT(a, W.Z), absurd(hyp(LT(a, W.Z)), pa(5, a), EQ(e(scan(W.Z)), W.O))),
                    intro(LE(W.Z, a), zero))

    def step(e, old):
        first, last = split(old)
        k = index
        link = scan.step.use(e)
        i = scan(k)
        ar = e.bound(other, n)

        def advance(no):
            return combine(link, lift(value(e, entries, no), lambda v: add(e(i), v)), pa(1, e(i)))

        def absent(neq):
            hit = hyp(f(other, k))
            same = apply(many(single, (other, ar), (a, lo), (k, e.bound(k, n))), flag, hit)
            return prove_by_contra(hit.f, same, neq)
        latest = hyp(LT(a, suc(k)))

        def earlier(less):
            off = prove_by_contra(EQ(a, k), D.L(hyp(EQ(a, k)), less), pa(15, k))
            return trans(advance(absent(off)), use(first, less))

        def here(same):
            yes = rw(same, lambda t: f(other, t), flag)
            return combine(link, eqop(use(last, same_le(flip(same))), value(e, entries, yes), add), smooth.zero_l(W.O))
        full = cases(use(at(D.last, a, k), latest), earlier(hyp(LT(a, k))), here(hyp(EQ(a, k))))
        future = hyp(LE(suc(k), a))
        before = lt_le(at(D.gt, k), future)
        bad = prove_by_contra(EQ(a, k), D.H(hyp(EQ(a, k)), before), pa(15, k))
        empty = trans(advance(absent(bad)), use(last, weak_lt(before)))
        return pair(intro(latest.f, full), intro(future.f, empty))
    loop = at_end(rolling([], index, n, goal(index), start, step), index, n)

    def end(e):
        witness = inst(present, other, e.bound(other, n))
        return get(witness, a, lambda l, hit: cut(l, cut(hit, use(proj(loop.use(e), 0), l))))
    return scan, prove([other], eq(scan(), W.O), end)


class Reindex:
    def __init__(self, name, i, j, k, f, indicator, laws):
        self.i, self.j, self.k = i, j, k
        self.f = f
        self.bit = indicator(i, j)
        assert S.limits[i] == S.limits[j]
        S.limits[k] = suc(S.limits[j])
        self.rows, self.row1 = axis(name + ' row', j, i, self.bit, f, proj(laws, 0))
        self.cols, self.col1 = axis(name + ' col', i, j, self.bit, lambda x, y: f(y, x), proj(laws, 1))

    def prove(self, name, left, right, first, last, equal):
        # left and right are expressions in their respective axes. first
        # and last give the prefix tables used to integrate those expressions.
        i, j, k = self.i, self.j, self.k
        g = self.bit
        z = g * left
        col = Scan(name + ' cols', i, [j], z)
        cs = Scan(name + ' cs', j, [], col())
        row = Scan(name + ' rows', j, [i], z)
        rs = Scan(name + ' rs', i, [], row())
        rect = Scan(name + ' rect', i, [k], row(k))
        change = switch([], i, j, col, cs, row, rs, rect, k)
        # Equality is required only on the graph of the permutation.
        def step(e):
            def hit(p):
                return lift(equal(e, p), lambda t: mul(e(g), t))

            def miss(p):
                def zero(v):
                    return combine(lift(value(e, g, p), lambda t: mul(t, v)), pa(12, W.Z, v), pa(9, v))
                return trans(zero(e(left)), flip(zero(e(right))))
            return by_cases(self.f(i, j), hit, miss)
        along = prove([i, j], eq(z, g * right), step)
        identity = prove([i, j], eq(z, left * g), lambda e: pa(12, e(g), e(left)))
        byrow = integrate(identity, j, [row, self.rows])
        bycol = integrate(along, i, [col, self.cols])

        def simplify(e, rule, weight, unit):
            v = e(weight)
            raw = rule.use(e)
            one = unit.use(e)
            return combine(raw, lift(one, lambda x: mul(v, x)), pa(10, v))
        rowwise = prove([i], eq(row(), left), lambda e: simplify(e, byrow, left, self.row1))
        colwise = prove([j], eq(col(), right), lambda e: simplify(e, bycol, right, self.col1))
        a = integrate(rowwise, i, [rs, *first])
        b = integrate(colwise, j, [cs, *last])
        return prove([], eq(a.ast[2], b.ast[2]), lambda e: combine(flip(a.use(e)), change.use(e), b.use(e)))


def generate():
    n, c, i, j, k = vs(2129, 5)
    S.limits.update({i: n, j: n})
    f = lambda i, j: tagged(63, i, j)
    home = Actual({'indicator': f}, {'left': c, 'right': c})
    a, b = atom('left', 1), atom('right', 1)
    g = atom('indicator', 2)
    u = Scan('a', i, [], a(i))
    v = Scan('b', j, [], b(j))
    op = Reindex('pi', i, j, k, f, g, assume('permutation', perm(n, f)))
    matched = given('match', [i, j], implies(f(i, j), eq(a(i), b(j))))
    rule = op.prove('pair', a(i), b(j), [u], [v], lambda e, p: use(matched.use(e), p))
    return close([n, c], rule.pr)


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(generate())
