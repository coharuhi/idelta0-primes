"""Protect all 17 node inputs and discharge the equality wrapper on the leaf point."""
from install_factory import *
from period_nodes import introduce
from test_nodes import peel


def public():
    return vv(3955, 14)


def binding():
    return vv(3842, 10) + vv(3853, 7)


def instantiate(p, params):
    h, b, Q, J, r, aux, *key = params
    return at(p, h, b, Q, J, r, *key, h, b, Q, aux)


def available(prog, u):
    guards = hyp(-W.expr[prog.f][1])
    raw = at(use(prog, guards), u)
    small = hyp(-W.expr[raw.f][1])
    return guards, small, use(raw, small)


def reader():
    args = binding()
    fs, t, k, v = args[:-3], *args[-3:]
    prog = instantiate(hyp(statement('install_factory')), fs)
    _, _, tree = available(prog, V(852))
    core = read_block(tree.f)(t, k, v)

    @cache
    def node(*actual):
        assert len(actual) == len(args)
        result = core
        for x, y in reversed(list(zip(args, actual))):
            result = Bex(x, suc(y), AND(EQ(x, y), result))
        return result
    return node


def prove(prog):
    setup_arrays()
    params = public()
    ctx, key = params[:6], params[6:]
    h, b, Q, J, r, aux = ctx
    q = radix(up(h))
    s, f = rep(q, 6), twice(W.O)
    u = V(852)
    raw = instantiate(prog, params)
    guards, fit, tree = available(raw, u)
    src = read_block(tree.f)
    node = reader()
    dst = lambda t, k, v: node(*params, t, k, v)
    t, k, v = vv(1310, 3)
    args = [*params, t, k, v]
    F = lambda y: protected([*ctx[:5], *key], y)
    G = lambda y: signal(ctx, key, y)
    distinguish(tree.f, block_formula(src, u, s, f, F))
    x, y = src(t, k, v), dst(t, k, v)
    left0 = introduce(y, args, hyp(x))
    right0 = peel(binding(), hyp(y), args)
    eq0 = equiv(x, y, left0, right0)
    match = intro_all([(t, suc(u)), (k, u), (v, suc(s))], intros([dy(t), LE(mul(t, suc(k)), u)], eq0))
    a, z = F(k), G(k)
    eq1 = equiv(a, z, peel([point_name()], hyp(a), [k]), introduce(a, [k], hyp(z)))
    leaves = intro_all([(k, u)], eq1)
    final = transfer(tree, match, leaves, u, s, f, src, dst, F, G)
    return gens(ctx, intro(guards.f, gens([*key, u], intro(fit.f, final))))


if __name__ == '__main__':
    certify(prove)
