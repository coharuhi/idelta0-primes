"""Restrict a fixed positive number of interpolated coordinates simultaneously."""
import cells as C
from cells import *
import columns as CL
from contextlib import contextmanager


def path(n, t):
    if n == 0:
        return EQ(W.Z, W.Z)
    return conj(*(eqn(coord(i, t), x(i)) for i in range(1, n + 1)))


def pointbox(n):
    return [(C.t, C.q), *coords(n), (C.v, C.q)]


def target(n):
    out = eqn(ev(C.u, C.degree[n], C.t), C.v)
    g = chain(path(n, C.t), layer(n, C.r, C.v), out)
    for z, b in reversed(pointbox(n)):
        g = Ball(z, b, g)
    return Bex(C.u, C.K, g)


def constant():
    v, r, K, q, t = C.v, C.r, C.K, C.q, C.t
    flag = R(r, W.Z)

    def fixed(c, p, which):
        s = scope(at0())
        T, lt, info = s.take(inst(AP.head, *s.arg(c)), K)
        u = s.branch()
        pv = hyp(bit(r, v))
        value = use(proj(pv, which), p)
        same = point_read(u, t, ev(T, W.Z, t), c, info)
        eq = u.write(ev(T, W.Z, t), v, trans(same, flip(value)))
        inner = S.close(pointbox(0), u.finish(eq), [path(0, t), pv.f])
        return s.finish(give(target(0), T, lt, inner))
    # Evaluation witnesses depend on t and must remain inside its quantifier.
    return gen(r, by_cases(flag, lambda p: fixed(W.O, p, 0), lambda p: fixed(W.Z, p, 1)))


def selected(n, t, A):
    f = AND(path(n - 1, t), data(n, C.r, A))
    for z, b in reversed(coords(n - 1)):
        f = Bex(z, b, f)
    return f


@contextmanager
def specialization(n):
    # Only the matrix writer's column selector changes. It is an actual
    # formula in each LK line, even in the body of the induction.
    save = M.R
    old = E0.pieces.get('matrix')
    M.R = lambda t, A: selected(n, t, A)
    try:
        E0.pieces['matrix'] = M.matrix()
        yield CL.columns_result()
    finally:
        M.R = save
        if old is None:
            E0.pieces.pop('matrix')
        else:
            E0.pieces['matrix'] = old


def row(n, prev):
    j, tt, A, P = M.j, M.t, M.A, M.P
    r, d, q, K = C.r, C.d, C.q, C.K
    l = through(j, d)
    old = C.degree[n - 1]
    s = scope(C.rights[n - 1], restrict(j, d, l, C.dc))
    Y, ly, every = s.take(at(prev, child(r, j)), K)
    test = hyp(selected(n, tt, A))
    vs = [a for a, _ in coords(n - 1)]

    def read(*rows):
        *bounds, body = rows
        cond, tab_ = split(body)
        z = s.branch()
        a, la, earlier, left_ = read_word(z, A, tab_, j, l)
        inputs = [qarg(tt), *zip(vs, bounds), (a, la)]
        out = apply(many(every, *inputs), cond, earlier)
        val = ev(Y, old, tt)
        eq = trans(z.read_eq(val, a, out), flip(left_))
        return z.finish(z.write(val, dig(A, j), eq))
    one = S.close([(tt, q), (A, K)], wrap_ex(test, vs, read), [test.f])
    body = IF(test.f, eqn(ev(P, old, tt), dig(A, j)))
    goal = Bex(P, K, Ball(tt, q, Ball(A, K, body)))
    return S.close([(j, C.side)], s.finish(give(goal, Y, ly, one)))


def advance(n, prev):
    r, d, K, t, v = C.r, C.d, C.K, C.t, C.v
    with specialization(n) as general:
        engine = apply(at(general, d, C.degree[n - 1]), C.rights[n], C.dq)
        along = many(engine, *map(qarg, axis(n)))
        chosen = use(along, row(n, prev))
    s = scope(C.rights[n], C.dc)
    T, lt, info = s.take(chosen, K)
    u = s.branch()
    at_path = hyp(path(n, t))
    if n == 1:
        previous, current = refl(W.Z), at_path
    else:
        *terms, current = split(at_path, n)
        previous = pack(*terms)
    inp = hyp(layer(n, r, v))
    A, G, tab_, fits_, value = open_layer(u, inp)
    sel = intro_exists(selected(n, t, A), [qarg(z) for z, _ in coords(n - 1)], pair(previous, tab_))
    for_col = use(many(info, qarg(t), s_arg(u, A, K)), sel)
    applies = use(inst(for_col, *s_arg(u, G, K)), rebind(fits_, (M.j, C.side)))
    P = ev(T, C.degree[n], t)
    arg = coord(n, t)
    base = u.read_eq(P, ev(G, d, arg), applies)
    hit = u.read_eq(arg, x(n), current)
    moved = rw(flip(hit), lambda y: eqn(ev(G, d, y), v), value)
    top = u.read_eq(ev(G, d, u.val(arg)), v, moved)
    ans = u.write(P, v, trans(base, top))
    body = S.close(pointbox(n), u.finish(ans), [at_path.f, inp.f])
    return gen(r, s.finish(give(target(n), T, lt, body)))


def compute_lines(dim):
    out = constant()
    for n in range(1, dim + 1):
        out = advance(n, out)
        print('quadratic', n, W.proofs, len(W.expr), flush=True)
    return S.close(params(dim), out)


if __name__ == '__main__':
    setup(sys.argv[1], int(sys.argv[2]))
    W.finish(C.theorem(compute_lines(C.dim)))
