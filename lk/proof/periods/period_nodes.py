"""Protect the inputs of the nested two-pass graph with bounded equality witnesses.

All four inputs and the value can later be terms containing bound variables of
the rate graph. We prove that the resulting relation still satisfies every law.
"""
from graphs175 import *
from locations import smalltree


def protect(T):
    keys = vv(3950, 5)
    core = T(*keys)

    @cache
    def node(*args):
        f = core
        for key, arg in reversed(list(zip(keys, args))):
            f = Bex(key, suc(arg), AND(EQ(key, arg), f))
        return f
    return node


def eliminate(p, args):
    def peel(p, j):
        if j == len(args):
            return p
        x = V(3950 + j)

        def enter(lx, g):
            e, pr = split(g)
            assert D.data(e) == (x, args[j])
            child = cut(e, cut(pr, W.subst_lemma(x, pr.f, x, args[j])))
            return peel(child, j + 1)
        return get(p, x, enter)
    return peel(p, 0)


def introduce(f, args, p):
    if not args:
        assert p.f == f
        return p
    x = args[0]
    var, body0 = W.expr[f][1:]
    body = parts(W.sub(body0, var, x), 3)[2]
    return give(f, x, at(D.gt, x), pair(refl(x), introduce(body, args[1:], p)))


def convert(source, n, M, w, s, loc, test):
    period, i = V(978), V(2390)
    k, y, d, z, p, a, b = vv(2391, 7)
    cap = suc(s)
    T = protect(get_graph(source, n, M, w))

    def node(k, y, a):
        return T(period, i, k, y, a)
    lp, li = hyp(LT(period, suc(w))), hyp(LT(i, w))
    total, one, step, same, leaf = split(law(source, period, lp, i, li), 5)

    def enter(la, p):
        converted = introduce(node(k, y, a), [period, i, k, y, a], p)
        return give(Bex(a, cap, node(k, y, a)), a, la, converted)
    idx = [(k, suc(n)), (y, M)]
    exists = intro_all(idx, get(many(total, *slots0(idx)), a, enter))

    def motion(idx, conditions, readings, rule):
        nodes = [node(*args) for args in readings]
        values = [eliminate(hyp(f), [period, i, *args]) for args, f in zip(readings, nodes)]
        result = apply(many(rule, *slots0(idx)), *map(hyp, conditions), *values)
        return intro_all(idx, intros([*conditions, *nodes], result))
    exact = motion([*idx, (a, cap), (b, cap)], [], [(k, y, a), (k, y, b)], one)
    local = motion([(k, n), (d, M), (y, M), (z, M), (p, cap), (a, cap), (b, cap)],
        [loc(k, d), change(M, d, y, z)], [(suc(k), y, p), (k, y, a), (k, z, b)], step)
    root = motion([(y, M), (a, cap), (b, cap)], [], [(n, y, a), (n, W.Z, b)], same)
    bottom = motion([(y, M), (a, cap)], [], [(W.Z, y, a)], leaf)
    out = pack(exists, exact, local, root, bottom)
    distinguish(out.f, smalltree(n, M, s, twice(W.O), loc, node, lambda y: test(i, period, y)))
    return intro_all([(period, suc(w)), (i, w)], out)


def prove(given):
    setup_arrays()
    fields, idx, params, _ = coordinates()
    hs = site_assumptions(fields, idx)
    M, w, loc, test = image_test(fields, idx, params)
    n = row(idx[-1])
    s = rep(radix(up(fields[0])), 6)
    old = law(given, *fields, *idx, *params, *map(hyp, hs))
    print('Codes', len(parameters(old)), flush=True)
    new = open_codes(old, lambda data: convert(data, n, M, w, s, loc, test))
    return gens([*fields, *idx, *params], intros(hs, new))


if __name__ == '__main__':
    certify(prove)
