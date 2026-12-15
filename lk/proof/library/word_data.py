"""A short list of binary tests at each vertex. One common scale and one local error."""
from tree_data import *


def hit(i, y):
    return tagged(230, [i, y], W.Z)


def node(j, k, y, v):
    return tagged(231, [j, k, y], v)


def indicator(test, v, s):
    return AND(IF(test, EQ(v, s)), IF(-test, EQ(v, W.Z)))


def count(w, f, v, frm=None):
    return scan(w, W.O, lambda i, t: indicator(f(i), t, W.O), w, v, frm=frm)


def aggregate(w, s, T=node, frm=None):
    return lambda k, y, v: scan(w, s, lambda i, t: T(i, k, y, t), w, v, idx=3880, frm=frm)


def family(n, u, w, s, e, loc=mask_at, T=node, test=hit):
    j, k, y, d, z, p, a, b = vv(2390, 8)
    cap = suc(s)
    val = lambda k, y, v: T(j, k, y, v)
    return Ball(j, w, conj(Ball(k, suc(n), Ball(y, u, Bex(a, cap, val(k, y, a)))),
           every([(k, suc(n)), (y, u), (a, cap), (b, cap)], [val(k, y, a), val(k, y, b)], EQ(a, b)),
           every([(k, n), (d, u), (y, u), (z, u), (p, cap), (a, cap), (b, cap)],
                 [loc(k, d), change(u, d, y, z), val(suc(k), y, p), val(k, y, a), val(k, z, b)], pairlaw(p, a, b, e)),
           every([(y, u), (a, cap), (b, cap)], [val(n, y, a), val(n, W.Z, b)], EQ(a, b)),
           every([(y, u), (a, cap)], [val(W.Z, y, a)], indicator(test(j, y), a, s))))


def walk_hs(x, u, w, s, e, loc=mask_at, T=node, test=hit):
    n = row(x)
    c = mul(w, s)
    return [dy(u), *layout(u, n, loc), *guards(w, s), guards(w, W.O)[6], *guards(n, c)[6:],
            guards(x, cell(c))[6], family(n, u, w, s, e, loc, T, test)]


def epsilon(x, w, e):
    return twice(mul(row(x), mul(w, e)))


def root_of(x, w, s, r, T=node, frm=None):
    return aggregate(w, s, T, frm)(row(x), W.Z, r)


def hit_next(i, y):
    return tagged(233, [i, y], W.Z)


def node_next(j, k, y, v):
    return tagged(234, [j, k, y], v)


def two_hs(x, u, w, s, e):
    return [*walk_hs(x, u, w, s, e), family(row(x), u, w, s, e, mask_at, node_next, hit_next)]


def centers(x, w, s, r, t):
    return [root_of(x, w, s, r), root_of(x, w, s, t, node_next)]


def scaled_cross(F, r, t, s, b, a, d):
    p, q, l = twice(t), twice(r), mul(twice(s), b)
    return EQ(add(a, mul(F, add(mul(p, p), mul(q, l)))), add(d, mul(F, add(mul(p, l), mul(q, p)))))


def aux_vars():
    return vv(1252, 8) + vv(1268, 24)


def base_vars(v):
    return v[:8] + v[-8:]


def moved_sizes(x, c, v):
    return [*sizes(x, c, v[:8]), *ran(v[8:16], suc(mul(x, c))), *ran(v[16:24], suc(mul(x, cell(c)))), *ran(v[24:], suc(c))]


def source(y, x, c, u, T, loc, v, frm=None):
    return readings(x, c, components(u, y, loc, T), v, frm)


def lower_flip(u, i, y, z, loc=mask_at):
    d = V(1707)
    return Bex(d, u, AND(loc(num(i), d), change(u, d, y, z)))


def shear_record(x, c, u, y, i, T, loc, v, frm=None):
    # Source-lane order 9,8,11,10. Use the destination lane at the transformed point.
    h = 2 * (1 - i % 2)
    a = 2 * i
    new = base_vars(v)
    new[h:h + 2] = v[8 + a:10 + a]
    new[4 + h:6 + h] = v[16 + a:18 + a]
    facts = source(y, x, c, u, T, loc, new, frm)
    return [*facts[h:h + 2], *facts[4 + h:6 + h]]


def motion_tests(x, u, w, s, points, v, loc=mask_at, tree=node, frm=None):
    c = mul(w, s)
    T = aggregate(w, s, tree, frm)
    y, *neighbors = points
    return [conj(*source(y, x, c, u, T, loc, base_vars(v), frm)),
            *[conj(*shear_record(x, c, u, neighbors[i ^ 1], i, T, loc, v, frm)) for i in range(4)],
            *[components(u, neighbors[i + 4], loc, T)(num(i), v[25 + 2 * i], v[24 + 2 * i]) for i in range(4)]]
