"""Entry and product formulas in the four matrices of the variance proof."""
from test_nodes import *
from xormask import graph


def length(x, g):
    return [twice(twice(x)), x, x, row(x)][g]


def base_rules(x, u, c, e, r, loc=mask_at, T=entry):
    n = row(x)
    return [dy(u), *layout(u, n, loc), *rules(n, u, c, e, r, loc, T)]


def wire(i, l):
    return add(twice(i), l)


def shear_map(u, y, z, count, displacement, lane, control, loc=mask_at):
    j, m = V(3583), V(3603)
    on = Bex(m, u, AND(loc(wire(j, control), m), bit(m, y)))

    def mask(t):
        return Bex(j, count, AND(loc(wire(add(j, displacement), lane), t), on))
    return graph(u, mask, y, z)


def shifted_part(x, u, loc, T, digits, y, a, b):
    v = V(3750)
    i, p, r, s, l = digits
    move = shear_map(u, y, v, add(x, p), suc(s), l, r, loc)
    dest = wire(add(add(i, p), suc(s)), l)
    return Bex(v, u, AND(move, components(u, v, loc, T)(dest, a, b)))


def matrix_term(x, u, g, loc=mask_at, T=entry):
    def value(X, y, a, b):
        if g == 3:
            return components(u, y, loc, T)(X, a, b)
        if g in (1, 2):
            return components(u, y, loc, T)(index(X, g - 1), a, b)
        i, p, r, s, l = digits = vv(950, 5)
        label = conj(EQ(X, wire(wire(i, p), r)), EQ(add(p, s), W.O), EQ(add(r, l), W.O))
        bounds = [(i, x), *ran(digits[1:], twice(W.O))]
        return nested(bounds, AND(label, shifted_part(x, u, loc, T, digits, y, a, b)))
    return value


def list_rules(K, u, c, X):
    i, j, p, s, a, b = vv(892, 6)
    y = V(3303)
    bound = suc(c)
    bs = [(i, K), (y, u)]
    return [every(bs, [], nested(ran([p, s], bound), X(i, y, p, s))),
            every([*bs, *ran([p, s, a, b], bound)], [X(i, y, p, s), X(i, y, a, b)], AND(EQ(p, a), EQ(s, b)))]


def signed0(i, y, p, s):
    return tagged(238, [i, y, p], s)


def single(c, X, side, i, y, p):
    t = V(898)
    return Bex(t, suc(c), X(i, y, t, p) if side else X(i, y, p, t))


def joined(c, X, i, y, p, s):
    return AND(single(c, X, 0, i, y, p), single(c, X, 1, i, y, s))


def product(side, a, b, f, g):
    return add(mul(a, g if side else f), mul(b, f if side else g))


def product_record(c, X, side, i, j, y, t, atom=EQ):
    a, b, f, g = vals = vv(860, 4)
    content = conj(joined(c, X, i, y, a, b), joined(c, X, j, y, f, g), atom(t, product(side, *vals)))
    return nested(ran(vals, suc(c)), content)


def product_test(c, X, side, i, j, y, t):
    return product_record(c, X, side, i, j, y, t, LT)
