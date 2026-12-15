"""Simultaneous induction for the field, dyadic size and parity character."""
from level import *
import smooth as S
import tower as T
import reuse


def start(path):
    init(path)
    S.Z, S.O, S.two = W.Z, W.O, twice(W.O)
    S.a, S.c, S.k, S.l, S.z, S.q, S.f = vv(240, 7)


def iff(f, g):
    return AND(IF(f, g), IF(g, f))


def agree_bits(x, y):
    return iff(S.even(x), S.even(y))


def par(x, y, z):
    return iff(S.even(z), agree_bits(x, y))


def parity(q):
    x, y, z = inputs(3)
    return guards(q, [x, y, z], IF(graph(q, '+', x, y, z), par(x, y, z)))


def strong(q):
    return conj(good(q), S.dy(q), parity(q))


def compose(p, r):
    a, b = split(p)
    c, d = split(r)
    left = -W.expr[a.f][1]
    right = -W.expr[d.f][1]
    return pair(intro(left, use(c, use(a, hyp(left)))), intro(right, use(b, use(d, hyp(right)))))


def symmetry(p):
    a, b = split(p)
    return pair(b, a)


def lift_bits(x, y, z, e0, e1, e2, old):
    # Even(z) iff Even(z0), similarly for the two inputs.
    def change(pr, l, r):
        return compose(compose(l, pr), symmetry(r))
    prev, back = split(old)
    yes = use(prev, use(proj(e2, 0), hyp(S.even(z))))
    first = intro(S.even(z), change(yes, e0, e1))
    take = change(hyp(agree_bits(x, y)), symmetry(e0), symmetry(e1))
    rev = intro(agree_bits(x, y), use(proj(e2, 1), use(back, take)))
    return pair(first, rev)


def zeros():
    e0 = give(S.even(W.Z), W.Z, at(D.gt, W.Z), pa(1, W.Z))
    u = V(1080)

    def odd(_, e):
        def zero(zero_):
            eq = combine(flip(e), lift(flip(zero_), twice), pa(1, W.Z))
            return H(eq, pa(6))

        def pos(p):
            lo = L(S.zero_l(u), add_lt(p, u))
            return le_lt(use(pa(7, u), p), H(e, lo))
        return caseZero(u, lambda eq: absurd(zero(eq), pa(15, W.Z), -S.even(W.O)),
                            lambda p: reject(pos(p), -S.even(W.O)))
    goal = S.even(W.O)
    return e0, prove_by_contra(goal, hyp(goal), get(hyp(goal), u, odd))


def put_even(eq):
    v, n = ends(eq)
    a = W.expr[v][1]
    lt = D.bounded_succ(right(eq, D.in_sum(a, a)))
    return give(S.even(n), a, lt, eq)


def low(q, c, half, a, b):
    # Remove the even high part 2*(c*b) without an integer subtraction.
    v = word(q, a, b)
    d = mul(c, b)
    eq = combine(lift(flip(half), lambda u: word(u, a, b)), lift(distribute_right(c, c, b), lambda u: add(u, a)))
    k, w = V(1081), V(1082)

    def backward(_, same):
        res = combine(four(d, k, d, k), lift(same, lambda u: add(twice(d), u)), flip(eq))
        return put_even(res)

    def forward(_, same):
        e = trans(same, eq)
        le = S.halve_le(right(flip(e), D.in_sum(twice(d), a)))

        def difference(r, e2):
            val = combine(flip(four(d, r, d, r)), lift(e2, twice), e)
            return put_even(cancel_left(val, twice(r), a))
        return S.gap_le(d, k, w, le, difference)
    return pair(intro(S.even(v), get(hyp(S.even(v)), k, forward)),
                intro(S.even(a), get(hyp(S.even(a)), k, backward)))


def prove_par(backend, verify):
    x, y, z = inputs(3)
    q = backend.q
    g = graph(q, '+', x, y, z)

    def work(e):
        a, b = e[x], e[y]
        u, _, cell_ = backend.cell('+', a, b)
        vx, vy = backend.eq[x], backend.eq[y]
        vz = use(proj(inst(cell_, z, hyp(LT(z, q))), 0), transport(q, '+', vx, vy, z, hyp(g)))
        val = verify(a, b, u)
        val = rw(flip(vx), lambda s: par(s, last(vy), last(vz)), val)
        val = rw(flip(vy), lambda s: par(x, s, last(vz)), val)
        return rw(flip(vz), lambda s: par(x, y, s), val)
    return intro_all([(v, q) for v in [x, y, z]], intro(g, backend.run(2, work)))


def bottom(dy2):
    tab = conj(*table().values())
    basic = use(reuse.copy('base'), hyp(tab))
    e0, e1 = zeros()

    def verify(a, b, u):
        def implication(x, y):
            if x == W.O:
                return intro(S.even(x), absurd(hyp(S.even(x)), e1, S.even(y)))
            if y == W.O:
                return intro(S.even(x), absurd(hyp(S.even(u)), e1, S.even(y)))
            return intro(S.even(x), e0)
        left = intro(S.even(u), pair(implication(a, b), implication(b, a)))
        if u == W.Z:
            right = e0
        else:
            yes = use(proj(hyp(agree_bits(a, b)), 0 if a == W.Z else 1), e0)
            right = absurd(yes, e1, S.even(u))
        return pair(left, intro(agree_bits(a, b), right))
    return intro(tab, pack(basic, dy2, prove_par(Base(hyp(tab)), verify)))


def prove():
    dbl = S.dy_double()
    prod = S.dy_product(dbl, S.dy_half())
    seed = bottom(use(at(dbl, W.O), S.dy_one()))
    ext = reuse.copy('extension')
    B, s = V(760), V(761)
    q, c, d = vv(780, 3)

    def result(s):
        return IF(mark(s), strong(s))

    def I(B):
        return IF(T.path(B), Ball(s, B, result(s)))
    small = hyp(LT(s, W.Z))
    initial = intro(T.path(W.Z), intro_all([(s, W.Z)], absurd(small, pa(5, s), result(s))))
    rules = hyp(T.path(suc(B)))
    lower = intro_all([(s, B)], inst(rules, s, lt_trans(hyp(LT(s, B)), at(D.gt, B))))
    earlier = use(hyp(I(B)), lower)
    m = hyp(mark(B))
    node = use(inst(rules, B, at(D.gt, B)), m)
    _, f, g = W.expr[node.f]
    same, table_ = split(hyp(f))
    base = rw(flip(same), strong, use(seed, table_))

    def extend(lq, lc, info):
        sq, mark_, half, local_ = split(info, 4)
        full, dy, parity0 = split(use(inst(earlier, q, lq), mark_), 3)
        laws, old = split(full)

        def get_half(_, e):
            twice_d, missing = split(e)
            same = doubled_eq(d, c, trans(twice_d, flip(half)))
            previous = rw(same, lambda t: miss(q, t), missing)
            up = apply(at(ext, q, c), lc, half, local_, laws, previous)
            backend = Extension(q, c, lc, half, local_, laws, previous)

            def verify(a, b, u):
                p = backend.p
                terms = [a, b, u]
                words = [backend.rep(v)[0] for v in terms]
                old = use(many(parity0, *p.args(*[v[0] for v in terms])), p.graph(u[0]))
                bits = [low(q, c, half, *map(p.val, v)) for v in terms]
                return lift_bits(*words, *bits, old)
            val = prove_par(backend, verify)
            dy2 = use(at(use(at(prod, q), dy), q), dy)
            return rw(flip(sq), strong, pack(up, dy2, val))
        return get(old, d, get_half)
    top = intro(m.f, cases(node, base, wrap_ex(hyp(g), [q, c], extend)))
    le = D.from_succ(s, B, hyp(LT(s, suc(B))))
    final = D.with_le(le, lambda lt: inst(earlier, s, lt), lambda e: rw(flip(e), result, top))
    step = intro(rules.f, intro_all([(s, suc(B))], final))
    return induction(B, I(B), initial, step)


if __name__ == '__main__':
    start(sys.argv[1])
    W.finish(prove())
