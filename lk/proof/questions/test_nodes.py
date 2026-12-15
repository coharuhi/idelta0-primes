"""Bound the eight node arguments separately to prevent capture in matrix and motion formulas."""
from test_bank import *


def shield(keys, T):
    core = T(*keys)

    @cache
    def node(*args):
        f = core
        assert len(keys) == len(args)
        for key, arg in reversed(list(zip(keys, args))):
            f = Bex(key, suc(arg), AND(EQ(key, arg), f))
        return f
    return node


def peel(keys, p, args):
    if not keys:
        return p
    x, *rest = keys

    def enter(lx, g):
        e, pr = split(g)
        assert D.data(e) == (x, args[0])
        child = cut(e, cut(pr, W.subst_lemma(x, pr.f, x, args[0])))
        return peel(rest, child, args[1:])
    return get(p, x, enter)


def test_graph(source, n, M, q):
    idx = contexts(q)
    item = many(source, *slots0(idx))
    t = tree_graph(item, n, M)

    @cache
    def read(*args):
        result = t(*args[-3:])
        for (x, _), a in zip(idx, args):
            result = W.sub(result, x, a)
        return result
    return read


def key_vars():
    return vv(3941, 8)


def protect_bank(source, n, M, q, loc):
    idx = contexts(q)
    context = [x for x, b in idx]
    k, y, d, z, p, a, b = vv(2391, 7)
    s = rep(q, 7)
    cap = suc(s)
    keys = key_vars()
    T = shield(keys, test_graph(source, n, M, q))

    def node(k, y, a):
        return T(*context, k, y, a)
    total, one, step, same, leaf = split(many(source, *slots0(idx)), 5)

    def enter(la, p):
        converted = introduce(node(k, y, a), [*context, k, y, a], p)
        return give(Bex(a, cap, node(k, y, a)), a, la, converted)
    at_node = [(k, suc(n)), (y, M)]
    exists = intro_all(at_node, get(many(total, *slots0(at_node)), a, enter))

    def motion(idx, conditions, readings, rule):
        nodes = [node(*args) for args in readings]
        values = [peel(keys, hyp(f), [*context, *args]) for args, f in zip(readings, nodes)]
        result = apply(many(rule, *slots0(idx)), *map(hyp, conditions), *values)
        return intro_all(idx, intros([*conditions, *nodes], result))
    exact = motion([*at_node, (a, cap), (b, cap)], [], [(k, y, a), (k, y, b)], one)
    local = motion([(k, n), (d, M), (y, M), (z, M), (p, cap), (a, cap), (b, cap)],
        [loc(k, d), change(M, d, y, z)], [(suc(k), y, p), (k, y, a), (k, z, b)], step)
    root = motion([(y, M), (a, cap), (b, cap)], [], [(n, y, a), (n, W.Z, b)], same)
    bottom = motion([(y, M), (a, cap)], [], [(W.Z, y, a)], leaf)
    out = pack(exists, exact, local, root, bottom)
    distinguish(out.f, smalltree(n, M, s, twice(W.O), loc, node, lambda y: question(context[:4], context[4], y)))
    return intro_all(idx, out)


def prove(given):
    setup_arrays()
    fields, idx, params, _ = coordinates()
    hs = site_assumptions(fields, idx)
    M, w, loc, test = image_test(fields, idx, params)
    n = row(idx[-1])
    q = radix(up(fields[0]))
    old = law(given, *fields, *idx, *map(hyp, hs))
    print('Codes', len(parameters(old)), flush=True)
    new = open_codes(old, lambda data: protect_bank(data, n, M, q, loc))
    return gens([*fields, *idx], intros(hs, new))


if __name__ == '__main__':
    certify(prove)
