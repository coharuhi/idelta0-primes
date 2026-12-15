"""Two trees with proportional leaves can be compared in either direction at the root."""
from block_compare import *


def deviation(x, y, E):
    return AND(LE(x, add(y, E)), LE(y, add(x, E)))


def terms(f):
    _, hi, lo = W.expr[-f]
    return lo, hi


def scaled_error(n, g, e, m, l):
    return mul(n, add(mul(m, g), mul(l, e)))


def prove():
    N, A0, n, u, a, c, g, e, m, l = vars0 = vv(1110, 10)
    p = V(1501)
    z, x = vv(1510, 2)
    loc = lambda k, d: position(A0, k, d)
    cmp = Comparison(n, u, [a, c], [g, e], [m, l], [False, True], W.Z, loc=loc)
    leaf = every([(p, u), *cmp.indices()], cmp.readings(W.Z, W.O, p, p, [z, x]), EQ(mul(m, z), mul(l, x)))
    hs = [*clock_terms(N, A0, n, u), *cmp.inputs(), leaf]
    *data, eq0 = map(hyp, hs)
    idx = slots0(cmp.indices())
    readings = list(map(hyp, cmp.readings(W.Z, W.O, p, p, [z, x])))
    same = apply(many(eq0, (p, hyp(LT(p, u))), *idx), *readings)
    root = list(map(hyp, cmp.readings(n, u, W.Z, W.Z, [z, x])))
    goal = deviation(mul(m, z), mul(l, x), scaled_error(n, g, e, m, l))

    def one(name, lower):
        cmp.positive = [lower, not lower]
        target = cmp.inequality([z, x])
        small = setup_normal()[1](same_le(flip(same) if lower else same), *terms(target))
        test = intro_all([(p, u), *cmp.indices()], intros([f.f for f in readings], small))
        known = law(previous(name), N, A0, n, u, W.Z, a, c, g, e, m, l, *data, test)
        result = apply(many(known, *idx), *root)
        return setup_normal()[1](result, *terms(parts(goal, 2)[int(lower)]))
    conclusion = pair(one('block_upper', False), one('block_lower', True))
    return gens(vars0, intros(hs, intro_all(cmp.indices(), intros([f.f for f in root], conclusion))))


if __name__ == '__main__':
    run(prove)
