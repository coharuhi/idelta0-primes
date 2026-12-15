"""Read a tree through a bounded expansion of a single common design number."""
from tuple_numbers import *
from block_transfer import *


def design_names():
    return vv(3060, encoding_arity())


def opening_names():
    return vv(3085, encoding_arity())


def numbered_node(xs, t, k, v):
    return tagged(335, [*xs, t, k], v)


def decoded_node(code, T):
    ys = opening_names()
    idx = ran(ys, suc(code))
    return lambda t, k, v: nested(idx, AND(EQ(encode_tuple(ys), code), T(ys, t, k, v)))


def unpack_entries(xs, code, equality, T):
    ys = opening_names()
    n = len(xs)
    num = previous('tuple_numbers')
    bounds0 = split(proj(at(num, *xs), 0), n)
    unique = at(proj(at(num, *ys), 1), *xs)
    bounds = [under(right(equality, p)) for p in bounds0]
    target = decoded_node(code, T)
    t, k, v = vv(1310, 3)
    a, b = T(xs, t, k, v), target(t, k, v)
    forward = witness(b, *[y for pair0 in zip(xs, bounds) for y in pair0], pair(equality, hyp(a)))

    def back(*data):
        cond, old = split(data[-1])
        eqs = split(use(unique, trans(cond, flip(equality))), n)
        for i, p in enumerate(eqs):
            old = rw(p, lambda r: T([*xs[:i], r, *ys[i + 1:]], t, k, v), old)
        return old
    return equiv(a, b, forward, wrap_ex(hyp(b), ys, back))


def prove():
    xs = design_names()
    code, u, s, f = fs = vv(3110, 4)
    t, k, v = vv(1310, 3)
    src = lambda t, k, v: numbered_node(xs, t, k, v)
    dst = decoded_node(code, numbered_node)
    eq = hyp(EQ(encode_tuple(xs), code))
    given = hyp(block_formula(src, u, s, f, flag))
    equiv0 = unpack_entries(xs, code, eq, numbered_node)
    match = intro_all([(t, suc(u)), (k, u), (v, suc(s))], intros([dy(t), LE(mul(t, suc(k)), u)], equiv0))
    same = intro_all([(k, u)], equiv(flag(k), flag(k), hyp(flag(k)), hyp(flag(k))))
    result = transfer(given, match, same, u, s, f, src, dst, flag, flag)
    return gens([*xs, *fs], intros([eq.f, given.f], result))


if __name__ == '__main__':
    run(prove)
