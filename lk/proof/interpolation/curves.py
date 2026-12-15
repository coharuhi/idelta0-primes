"""One- and two-sample interpolation for C(t)=y+t*(a+t*b)."""
from algebra import *
from fieldlevel import transport


def bindwords(q, xs, g):
    for x in reversed(xs):
        g = Bex(x, q, g)
    return g


def formula(q, body, out, start=810):
    steps, ends_ = flatten(body)
    env = {w: V(start + i) for i, (*_, w) in enumerate(steps[:-1])}
    env[ends_[0]] = out
    rs = [graph(q, k, env.get(x, x), env.get(y, y), env[z]) for k, x, y, z in steps]
    return bindwords(q, vv(start, len(steps) - 1), conj(*rs))


def realize(p, body, out, eq, start=810, alias=None):
    steps, _ = flatten(body)
    env = {}
    rows = []
    for k, x, y, w in steps:
        v = env[w] = (k, env.get(x, (alias or {}).get(x, x)), env.get(y, (alias or {}).get(y, y)))
        rows.append(p.graph(v))
    k, x, y = v
    rows[-1] = rw(eq, lambda z: graph(p.q, k, p.val(x), p.val(y), z), rows[-1])
    return intro_exists(formula(p.q, body, out, start), p.args(*list(env.values())[:-1]), pack(*rows))


def read(p, body, out, info, start=850):
    steps, _ = flatten(body)
    n = len(steps) - 1
    vs = vv(start, n)

    def got(*facts):
        p.bounds.update(zip(vs, facts[:-1]))
        rows = split(facts[-1], len(steps))
        env = {}
        for (k, x, y, w), r, o in zip(steps, rows, vs + [out]):
            a = env.get(x, refl(x))
            b = env.get(y, refl(y))
            u, v = p.term(first(a)), p.term(first(b))
            g = transport(p.q, k, a, b, o, r, False)
            env[w] = p.match((k, u, v), o, g)
        return env[w]
    return wrap_ex(info, vs, got)


def nzsum(p, t, s, neq):
    v = hyp(EQ(p.val(plus(t, s)), W.Z))
    return prove_by_contra(v.f, p.via(t, p.vary('+', v, s), s), neq)


def curve(y, t, a, b):
    return plus(y, times(t, plus(a, times(t, b))))


def take(q, axioms, vs, fn, hs=()):
    p = Pool(q, axioms, [(x, hyp(LT(x, q))) for x in vs])
    return intro_all([(x, q) for x in vs], intros(hs, p.finish(fn(p, *map(hyp, hs)))))


def prove():
    q = V(800)
    y, t, s, a, b, u, v, x, z = vv(801, 9)
    h = prior(q, hyp(field(q)))

    def c(t, a, b, x):
        return formula(q, curve(y, t, a, b), x)

    def total(p):
        term = curve(y, t, a, b)
        w, l = p.arg(term)
        return give(Bex(x, q, c(t, a, b, x)), w, l, realize(p, term, w, refl(w)))

    def unique(p, e, f):
        term = curve(y, t, a, b)
        return trans(flip(read(p, term, x, e)), read(p, term, z, f))

    def resolve(p, nt):
        r, unit = p.inverse(t, nt)
        U = times(plus(x, y), r)
        A = plus(U, times(t, b))
        w, l = p.arg(A)
        term = curve(y, t, A, b)
        proof = p.via(term, p.vary('+', p.vary('*', unit, plus(x, y)), y), x)
        return give(Bex(a, q, c(t, a, b, x)), w, l, realize(p, curve(y, t, w, b), x, proof, alias={w: A}))

    def remove(p, t, b, v, e, f, nt):
        l, r = read(p, curve(y, t, a, b), x, e), read(p, curve(y, t, u, v), x, f)
        d, g = plus(a, times(t, b)), plus(u, times(t, v))
        common = p.via(times(t, d), p.vary('+', trans(l, flip(r)), y), times(t, g))
        return p.cancel(t, d, g, nt, common)

    def single(p, nt, e, f):
        eq = remove(p, t, b, b, e, f, nt)
        return p.via(a, p.vary('+', eq, times(t, b)), u)

    def solve(p, nt, ns, neq):
        r, rt = p.inverse(t, nt)
        d, ds = p.inverse(s, ns)
        f, ft = p.inverse(plus(t, s), nzsum(p, t, s, neq))
        U, VV = times(plus(x, y), r), times(plus(z, y), d)
        B = times(plus(U, VV), f)
        A = plus(U, times(t, B))
        # Treat U, V and B as blocks in the calculation. Expanding every
        # product here would replicate their entire definitions.
        def drop(x, z):
            return combine(p.law('+a', x, z, z), p.vary('+', p.law('++', z), x, 1), p.law('+0', x))

        def evaluate(at_, d, val, o, unit):
            v = plus(o, y)
            return combine(p.vary('+', p.vary('*', val, at_, 1), y, 1),
                p.vary('+', p.vary('*', p.law('*c', v, d), at_, 1), y, 1),
                p.vary('+', flip(p.law('*a', at_, d, v)), y, 1),
                p.vary('+', p.vary('*', unit, v), y, 1),
                p.vary('+', p.law('*c', W.O, v), y, 1),
                p.vary('+', p.law('*1', v), y, 1), p.law('+c', y, v), drop(o, y))
        l1 = evaluate(t, r, drop(U, times(t, B)), x, rt)
        J = plus(t, s)
        M = plus(U, VV)
        coeff = combine(p.add(p.law('*c', t, B), p.law('*c', s, B)), flip(p.law('d', B, t, s)),
             p.law('*a', M, f, J), p.vary('*', p.law('*c', f, J), M, 1),
             p.vary('*', ft, M, 1), p.law('*1', M))
        value = combine(p.law('+a', U, times(t, B), times(s, B)), p.vary('+', coeff, U, 1),
            p.law('+c', U, M), p.vary('+', p.law('+c', U, VV), U), drop(VV, U))
        g1 = evaluate(s, d, value, z, ds)
        goal = bindwords(q, [a, b], AND(c(t, a, b, x), c(s, a, b, z)))
        aa, bb = p.val(A), p.val(B)

        def output(t, x, e):
            return realize(p, curve(y, t, aa, bb), x, e, alias={aa: A, bb: B})
        return intro_exists(goal, p.args(A, B), pair(output(t, x, l1), output(s, z, g1)))

    def two(p, nt, ns, neq, e, f, g, j):
        one = remove(p, t, b, v, e, g, nt)
        l = read(p, curve(y, s, a, b), z, f)
        r = read(p, curve(y, s, u, v), z, j)
        D, E = plus(a, times(s, b)), plus(u, times(s, v))
        common = p.via(times(s, D), p.vary('+', trans(l, flip(r)), y), times(s, E))
        other = p.cancel(s, D, E, ns, common)
        K = plus(t, s)
        match = p.via(times(K, b), p.add(one, other), times(K, v))
        bv = p.cancel(K, b, v, nzsum(p, t, s, neq), match)
        au = p.via(a, p.add(one, p.vary('*', bv, t, 1)), u)
        return pair(au, bv)
    one = [-EQ(t, W.Z)]
    both = one + [-EQ(s, W.Z), -EQ(t, s)]
    result = pack(take(q, h, [y, t, a, b], total),
          take(q, h, [y, t, a, b, x, z], unique, [c(t, a, b, x), c(t, a, b, z)]),
          take(q, h, [y, t, b, x], resolve, one),
          take(q, h, [y, t, b, x, a, u], single, one + [c(t, a, b, x), c(t, u, b, x)]),
          take(q, h, [y, t, s, x, z], solve, both),
          take(q, h, [y, t, s, x, z, a, b, u, v], two, both +
                 [c(t, a, b, x), c(s, a, b, z), c(t, u, v, x), c(s, u, v, z)]))
    return gen(q, intro(field(q), result))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(prove())
