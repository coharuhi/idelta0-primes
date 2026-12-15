"""One bounded predicate with parameters covers the four types of aligned indicator."""
from install_interval import *


def parameter_names():
    return vv(3913, 13)


def point_name():
    return V(3926)


def first_pred(ctx, j, p, i, s, z):
    h, b, Q, J, r = ctx[:5]
    q, K, D0, A, N, T = dimensions(h, b, Q)
    w = rep(q, 15)
    mod = suc(up(h))
    C = floor_size(q)

    def step(a, l, s, t):
        return machine(q, b, w, a, l, s, t)

    def probe(a, z, t):
        return view(A, N, a, z, t)
    slots = vv(2870, 4)
    program = alpha(lifted(q, mod, Q, J, C, *slots, probe, step))

    def fixed(*args):
        f = program
        for key, x in zip(slots, args):
            f = W.sub(f, key, x)
        return f

    def source(x, v):
        return endpoint0(q, mod, Q, J, C, j, p, x, v, fixed)
    return image0(source, b, s, i, z)


def by_height(ctx, j, p, i, level, y):
    h, b, Q, J, r = ctx[:5]
    q = radix(up(h))
    a, z = vv(3897, 2)
    bottom = AND(EQ(level, W.Z), first_pred(ctx, j, p, i, W.O, y))
    higher = Bex(a, suc(J), Bex(z, suc(Q), conj(EQ(level, suc(a)), rank(q, suc(up(h)), a, z),
                  first_pred(ctx, j, p, i, mul(r, z), y))))
    return OR(bottom, higher)


def forest_marks(ctx, j, p, i, Y, c, l, a, y):
    h, b, Q, J, r = ctx[:5]
    q, K, D0, A, N, T = dimensions(h, b, Q)
    w = rep(q, 15)
    M = mul(floor_size(q), Y)

    def probe(a, z, t):
        return view(A, N, a, z, t)

    def step(P, a, l, z, t):
        return machine(q, b, P, a, l, z, t)

    def word(c):
        def hit(index, y):
            u = V(1844)
            section = first_pred(ctx, suc(j), p, i, mul(r, Y), add(mul(M, c), u))
            walk = outcome(K, N, M, w, index, y, u, probe, step)
            return Bex(u, M, AND(section, walk))
        return hit

    def event(c):
        return hit_affine(w, c, a, y, word(c))
    d = V(1590)
    prefix = Bex(d, c, event(d))
    fresh = AND(event(c), Ball(d, l, -event(d)))
    joint = hit_joint(w, a, y, word(l), word(c))
    return prefix, fresh, joint


def signal(ctx, key, y):
    kind, j, p, i, Y, c, l, a = key
    main = by_height(ctx, j, p, i, Y, y)
    pre, one, two = forest_marks(ctx, j, p, i, Y, c, l, a, y)
    return choice(EQ(kind, num(3)), main, choice(EQ(kind, W.Z), pre, choice(EQ(kind, W.O), one, two)))


def protected(args, y):
    z = point_name()
    return Bex(z, suc(y), AND(EQ(z, y), signal(args[:5], args[5:], z)))


def prove():
    fs = parameter_names()

    @cache
    def edit(x, v):
        tag, args = locate(x)
        if tag != 330 or len(args) != 1 or v != W.Z:
            return R(x, v)
        return protected(fs, args[0])
    return gens(fs, expand.copy('top_factory', edit))


if __name__ == '__main__':
    run(prove)
