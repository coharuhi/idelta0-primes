"""Compose weight-dependent blocks by literal insertion of the two derivations."""
from common_anchor import *


def rename_start(items, read, bound, slot):
    """Wrap the old first argument. This permits name reuse in deeper blocks."""
    x, y = vs(1550, 2)
    s, t = vs(530, 2)
    a, b = vs(1570, 2)
    v = V(1560)

    def alias(start, t, v):
        return Bex(slot, suc(start), AND(EQ(slot, start), read(slot, t, v)))

    def old(start, t, v):
        z = V(3780)
        return get(hyp(alias(start, t, v)), z, lambda _, f:
                   rw(proj(f, 0), lambda j: read(j, t, v), proj(f, 1)))
    tot, cap, unique, initial, delta = items
    exists = Bex(v, bound, alias(x, y, v))

    def found(l, w):
        return give(exists, v, l, give(alias(x, y, v), x, at(D.gt, x), pair(refl(x), w)))
    e = gens([x, y], get(at(tot, x, y), v, found))

    def views(rule, x, y, terms):
        p = at(rule, x, y)
        for v in terms:
            p = inst(p, v, hyp(LT(v, bound)))
        return p

    def read_at(rule, x, y, terms):
        data = [old(x, y, k) for k in terms]
        p = apply(views(rule, x, y, terms), *data)
        return gens([x, y], intro_all([(k, bound) for k in terms],
                      intros([alias(x, y, k) for k in terms], p)))
    upper = read_at(cap, x, y, [a])
    single = read_at(unique, x, y, [a, b])
    u, v = vs(2600, 2)
    zero = gens([s], intro_all([(u, bound)], intro(alias(s, W.Z, u),
               use(inst(at(initial, s), u, hyp(LT(u, bound))), old(s, W.Z, u)))))
    nxt = at(delta, s, t)
    for k, j in [(u, suc(t)), (v, t)]:
        nxt = use(inst(nxt, k, hyp(LT(k, bound))), old(s, j, k))
    for k, j in [(v, t), (u, suc(t))]:
        nxt = gen(k, intros([LT(k, bound), alias(s, j, k)], nxt))
    return alias, [e, upper, single, zero, gens([s, t], nxt)]


def compose(depth):
    H, B, U, m, K = vars0 = [V(480), V(500), V(481), V(482), V(534)]
    src = at(reuse.copy('base'), *vars0)
    antecedents = []
    for _ in range(8):
        p = -W.expr[src.f][1]
        antecedents.append(p)
        src = use(src, hyp(p))
    width, cap = W.O, K
    x, t = vs(1550, 2)
    v = V(1560)
    for j in range(depth):
        items = split(src, 5)
        # Read the formula at x,t,v out of the totality clause.
        _, b0, f0 = W.expr[-items[0].f]
        _, b1, f1 = W.expr[f0]
        _, b2, f2 = W.expr[-f1]
        assert (b0, b1, b2) == (x, t, v)
        template = -W.expr[-f2][2]

        def read(s0, t0, w0):
            # A simultaneous substitution, including placeholders for
            # occurrences of formal variables in the incoming terms.
            buf = vs(3890, 3)
            f = template
            for old, new in zip((x, t, v), buf):
                f = W.sub(f, old, new)
            for old, new in zip(buf, [s0, t0, w0]):
                f = W.sub(f, old, new)
            return f
        aliased, items = rename_start(items, read, B, V(3800 + j % 2))

        def mapper(a, b):
            try:
                key, args = parts(a)
            except (AssertionError, ValueError, IndexError):
                return R(a, b)
            if key == 0:
                return R(a, b)
            assert key == 1 and len(args) == 2
            return aliased(*args, b)
        name = lambda k: k + 6 * (j % 2) if 2998 <= k <= 3003 else k
        step = at(expand.copy('step', mapper, name), *vars0, width, cap)
        step = apply(step, *map(hyp, antecedents[:8]), *items, pa(15, H))
        width, cap = mul(H, width), mul(H, cap)
        guard = LT(cap, B)
        antecedents.append(guard)
        src = use(step, hyp(guard))
    return gens(vars0, intros(antecedents, src))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(compose(int(sys.argv[2])))
