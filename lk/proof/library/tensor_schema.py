"""Goal builder for the fixed, expanded list of interpolation layers.
Only arithmetic syntax constructors and graph formulas are passed in.
"""


def tensor(dim, kind, *, q, h, K, var, zero, one, add, mul, eq, lt, op, R, both, conj, arrow,
           some, every, all_, read, trace, bit_test=None, fixed=None, disagree=None):
    def when(a, b):
        return arrow(a, b)

    def succ(x):
        return add(x, one)

    def each(xs, b, body):
        for x in reversed(xs):
            body = every(x, b, body)
        return body

    def choose(xs, b, body):
        for x in reversed(xs):
            body = some(x, b, body)
        return body

    def seq(i, n):
        return [var(k) for k in range(i, i + n)]
    r, d, v, w, t, U = seq(3810, 6)
    y, a, b = [seq(k + 1, dim) for k in (3690, 3730, 3770)]
    params = [z for xyz in zip(y, a, b) for z in xyz]
    xs = seq(3651, dim)
    if fixed is not None:
        d = fixed
    side = succ(d)
    deg = zero
    for _ in xs:
        deg = add(deg, add(d, d))

    def bit(j, z):
        test = R(j, zero) if bit_test is None else bit_test(j)
        return both(when(test, eq(z, one)), when(-test, eq(z, zero)))

    def horner(P, k, x, u):
        L = var(1840)
        return some(L, K, both(trace(P, x, L, k), read(L, k, u)))

    def point(P, k, x, z):
        u = var(2600)
        return some(u, q, both(horner(P, k, x, u), eq(u, z)))

    def fit(P, L):
        j = var(1989)
        u, z = seq(2600, 2)
        return every(j, side, choose([u, z], q, conj(horner(P, d, j, u), read(L, j, z), eq(u, z))))

    def graph(j, out):
        # Descend by adjoining one less significant digit each time,
        # then bind the data and the interpolant at the enclosing level.
        stages = []
        for k in range(dim - 1, -1, -1):
            i, z, A, P = seq(3500 + 4 * k, 4)
            stages.append((i, z, A, P, out, xs[k]))
            j = add(mul(j, side), i)
            out = z
        f = bit(j, out)
        for i, z, A, P, out, x in reversed(stages):
            table = every(i, side, some(z, q, both(read(A, i, z), f)))
            f = choose([A, P], K, conj(table, fit(P, A), point(P, d, x, out)))
        return f
    total = all_(r, some(v, q, graph(r, v)))
    unique = all_(r, each([v, w], q, arrow(graph(r, v), graph(r, w), eq(v, w))))
    j = r
    for x in reversed(xs):
        j = add(mul(j, side), x)
    hit = all_(r, every(v, q, when(graph(r, v), bit(j, v))))
    cells = both(each(xs, q, both(total, unique)), each(xs, side, hit))

    def path(i):
        s, z, c, l = seq(2600, 4)
        return choose([s, z, c, l], q, conj(op(q, '*', t, b[i], s), op(q, '+', a[i], s, z),
                    op(q, '*', t, z, c), op(q, '+', y[i], c, l), eq(l, xs[i])))
    cond = conj(*(path(i) for i in range(dim)))
    along = arrow(cond, graph(r, v), point(U, deg, t, v))
    restriction = each(params, q, all_(r, some(U, K, each([t, *xs, v], q, along))))
    result = {'cells': cells, 'lines': restriction, 'full': both(cells, restriction)}[kind]
    if fixed is not None:
        return both(result, disagree(q, graph))
    return all_(d, arrow(lt(d, q), lt(deg, succ(h)), result))
