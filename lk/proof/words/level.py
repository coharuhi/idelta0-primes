"""The local rule, and bounds on every certificate via recomputation."""
from invert import *
import invert as I0


def setup_level(path, src='invert'):
    global h, B, U, m, K, C, Z, O, two, cap, full, wide, expand0, seed0, builders, how, vars0, q, c, b, big, sc, half, room, func, short
    I0.init_inv(path, src)
    h, B, U, m, K, C, Z, O, two, cap = R0.h, R0.B, R0.U, R0.m, R0.K, R0.C, R0.Z, R0.O, R0.two, R0.cap
    full = I0.full
    wide = I0.wide
    if src == 'invert':
        expand0, seed0, ca, cm, da, dm = split(full, 6)
        builders = {'+': ca, '*': cm}
        how = {'+': da, '*': dm}
    q, c, b = vv(1510, 3)
    vars0 = [(q, C), (c, q), (b, cap)]
    big, sc, half, room, func, short = map(hyp, [LT(O, q), LT(sq(q), C), EQ(twice(c), q),
                                    LT(cost(b), h), functional(q), tight(q, b)])


def variables(k):
    return F.inputs(4) + vv(710, arity(k))


def local(q, c, k):
    vs = variables(k)
    out, ds = extend(q, c, k, vs)
    return F.guards(q, vs, chain(*(op(*d) for d in ds), exactcell(*out)))


def local_pair(q, c):
    return AND(local(q, c, '+'), local(q, c, '*'))


def baserule():
    cells, budgets = split(seed0)
    table = dict(zip(basewords(), split(cells, 8)))

    def single_(k):
        x, y, z, t = vv(1580, 4)

        def bits(v, fn):
            def lower(lt):
                zero = D.anti(D.from_succ(v, Z, H(flip(trans(pa(3, Z, O), pa(1, O))), lt)), pa(5, v))
                return fn(zero)
            return D.with_le(D.from_succ(v, O, hyp(LT(v, two))), lower, fn)

        def fixed(a, b):
            r, s = last(a), last(b)
            chart = table[k, r, s, F.bit(k, r, s)]

            def val(v):
                g = hyp(op(two, k, x, y, v))
                g = rw(a, lambda w: op(two, k, w, y, v), g)
                g = rw(b, lambda w: op(two, k, r, w, v), g)
                return use(proj(inst(chart, *guard(v, two)), 0), g)
            return trans(val(z), flip(val(t)))
        return close([(a, two) for a in (x, y, z, t)], [op(two, k, x, y, z), op(two, k, x, y, t)],
                     bits(x, lambda a: bits(y, lambda b: fixed(a, b))))
    return pack(cells, pair(single_('+'), single_('*')), budgets)


def inv(k, vs, g):
    return apply(many(how[k], guard(q, C), guard(c, q), *vs), big, sc, half, g)


def small(k, vs, bounds, facts):
    out, ds = extend(q, c, k, vs)
    env = {c: hyp(LT(c, q)), **dict(zip(vs, bounds))}
    compact = []
    for (_, t, x, y, z), data in zip(ds, facts):
        cert = proj(short, int(t == '*'))
        compact.append(use(many(cert, *[(a, env[a]) for a in (x, y, z)]), data))
    return apply(many(builders[k], *[guard(*d) for d in vars0], *zip(vs, bounds)),
                 big, half, sc, room, *compact)


def step(k):
    vs = variables(k)
    out, ds = extend(q, c, k, vs)
    _, _, x, y, value = out
    z = V(736)
    inputs = [(v, q) for v in vs]
    ls = [hyp(LT(v, q)) for v in vs]
    fs = [hyp(op(*d)) for d in ds]
    pred = op(sq(q), k, x, y, z)
    bound = D.discard(cost(b), h, room)
    built = small(k, vs, ls, fs)
    promote = apply(at(expand0, code(*out), up(b), h), bound, built)
    rev = rw(flip(hyp(EQ(z, value))), lambda t: op(sq(q), k, x, y, t), promote)
    pos = lt_trans(pa(6), big)
    low = A0.lt_pair(q, pos, ls[0], ls[1])
    high = A0.lt_pair(q, pos, ls[2], ls[3])
    source = inv(k, [(x, low), (y, high), guard(z, sq(q))], hyp(pred))
    other = vars_(k, 1520)

    def forward(*args):
        *bounds, body = args
        left, right, ze, *go = split(body, 3 + len(ds))
        b1, a1 = cmp(q, pos, vs[1], other[1], vs[0], other[0], ls[0], bounds[0], left)
        b2, a2 = cmp(q, pos, vs[3], other[3], vs[2], other[2], ls[2], bounds[2], right)
        orient = {c: refl(c), **dict(zip(vs, [a1, b1, a2, b2]))}
        env = {c: hyp(LT(c, q)), **dict(zip(vs, ls))}
        for j, ((_, t, u, v, w), g, d) in enumerate(zip(ds, go, fs)):
            l, r = orient[u], orient[v]
            a = other[j + 4]
            g = rw(flip(l), lambda i: op(q, t, i, last(r), a), g)
            g = rw(flip(r), lambda i: op(q, t, u, i, a), g)
            match = proj(func, int(t == '*'))
            orient[w] = apply(many(match, (u, env[u]), (v, env[v]), (w, env[w]), (a, bounds[j + 4])), d, g)
        _, term, l = W.expr[value]
        u = W.expr[term][2]
        return combine(ze, lift(flip(orient[l]), lambda t: F.word(q, t, last(orient[u]))),
                          lift(flip(orient[u]), lambda t: F.word(q, l, t)))
    rule = pair(intro(pred, wrap_ex(source, other, forward)), intro(EQ(z, value), rev))
    pr = close(inputs, [g.f for g in fs], intro_all([(z, sq(q))], rule))
    assert pr.f == local(q, c, k)
    return pr


def all_small(k):
    x, y, z = vv(1450, 3)
    vars_ = [(i, sq(q)) for i in [x, y, z]]
    hyp_ = hyp(op(sq(q), k, x, y, z))
    src = inv(k, [guard(*a) for a in vars_], hyp_)
    vs = F.vv(1540, 4 + arity(k))

    def rebuild(*args):
        *ls, info = args
        xeq, yeq, zeq, *fs = split(info, 3 + arity(k))
        result = small(k, vs, ls, fs)
        result = rw(flip(xeq), lambda t: certified(code(sq(q), k, t, last(yeq), last(zeq)), up(b)), result)
        result = rw(flip(yeq), lambda t: certified(code(sq(q), k, x, t, last(zeq)), up(b)), result)
        return rw(flip(zeq), lambda t: certified(code(sq(q), k, x, y, t), up(b)), result)
    return close(vars_, [hyp_.f], wrap_ex(src, vs, rebuild))


def unique_step(k, rule):
    # The first certificate supplies the entire input diagram. Apply the
    # cell equivalence to the second output on those inputs.
    x, y, z, t = vv(1580, 4)
    inp = [(a, sq(q)) for a in [x, y, z, t]]
    one, other = [hyp(op(sq(q), k, x, y, a)) for a in (z, t)]
    src = inv(k, [guard(*a) for a in inp[:3]], one)
    vs = vars_(k, 1560)

    def compare(*args):
        *ls, body = args
        xe, ye, ze, *fs = split(body, 3 + arity(k))
        second = rw(xe, lambda a: op(sq(q), k, a, y, t), other)
        second = rw(ye, lambda a: op(sq(q), k, last(xe), a, t), second)
        cell = apply(many(rule, *zip(vs, ls)), *fs)
        same = use(proj(inst(cell, *guard(t, sq(q))), 0), second)
        return trans(ze, flip(same))
    return close(inp, [one.f, other.f], wrap_ex(src, vs, compare))


def prove():
    bottom = baserule()
    rules = {k: step(k) for k in '+*'}
    new = pair(*rules.values())
    det = pair(*(unique_step(k, p) for k, p in rules.items()))
    budget = pair(*(all_small(k) for k in '+*'))
    up_ = close(vars0, [p.f for p in (big, sc, half, room, func, short)], pack(new, det, budget))
    return finish_frame(pack(expand0, bottom, up_))


if __name__ == '__main__':
    setup_level(sys.argv[1])
    W.finish(prove())
