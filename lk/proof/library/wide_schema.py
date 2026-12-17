"""One fixed derived theorem. The S node binds only in its last argument."""


from wide_depth import WIDE_DEPTH


def rule(mk, sub, h, B, U, b, N, K, i, r, F, depth=WIDE_DEPTH):
    def var(j):
        return mk('v', j)
    zero, one = mk('0'), mk('1')

    def or_(a, b):
        return mk('|', a, b)

    def lt(a, b):
        return mk('<', a, b)

    def mul(a, b):
        return mk('*', a, b)

    def add(a, b):
        return mk('+', a, b)

    def eq(a, b):
        return mk('=', a, b)

    def ex(a, f):
        return mk('E', a, f)

    def all_(a, f):
        return -ex(a, -f)

    def both(a, b):
        return -or_(-a, -b)

    def implies(a, b):
        return or_(-a, b)

    def every(x, n, f):
        return all_(x, implies(lt(x, n), f))

    def some(x, n, f):
        return ex(x, both(lt(x, n), f))

    def suc(a):
        return add(a, one)

    def conj(*xs):
        f = xs[-1]
        for x in reversed(xs[:-1]):
            f = both(x, f)
        return f

    def arrow(*xs):
        f = xs[-1]
        for x in reversed(xs[:-1]):
            f = implies(x, f)
        return f
    a, c, k, w, j, z, t, v, x, y, p, q, l = map(var, [240, 241, 242, 280, 281, 282, *range(3906, 3913)])

    def dy(u):
        even = some(k, suc(a), eq(add(k, k), a))
        return both(lt(zero, u), every(a, suc(u), every(c, suc(u), arrow(eq(mul(a, c), u), lt(one, a), even))))
    rank = both(dy(z), some(w, suc(z), both(eq(add(z, w), add(one, mul(B, w))),
                           some(j, suc(z), eq(w, add(mul(b, j), h))))))

    def weight(t, v):
        return sub(sub(F, i, t), r, v)

    def graph(t, v):
        return mk('G', h, B, U, b, N, t, v, i, r, F)

    def facts(g, bound):
        return [all_(t, some(v, B, g(t, v))), all_(t, every(x, B, implies(g(t, x), -lt(bound, x)))),
            all_(t, every(x, B, every(y, B, arrow(g(t, x), g(t, y), eq(x, y)))))]

    def read(g, u, a, f):
        return every(a, B, implies(g(u, a), f))
    base = read(graph, zero, p, eq(p, zero))
    step = every(t, N, read(graph, suc(t), p, read(graph, t, q, read(weight, t, l, eq(p, add(q, l))))))
    H = h
    for _ in range(depth):
        H = mul(H, H)
    return arrow(lt(h, b), eq(B, suc(b)), dy(B), some(z, suc(U), rank), lt(one, B),
        *facts(weight, K), lt(zero, h), lt(mul(H, K), B), -lt(H, N),
        conj(*facts(graph, mul(N, K)), base, step))
