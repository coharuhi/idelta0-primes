"""Install a moved lane term at its exact slot of the four-lane concatenation."""
from raw_columns import *


def b01(i):
    return W.O if i else W.Z


def digits_of(i, l):
    p, r = divmod(l, 2)
    return [i, b01(p), b01(r), b01(1 - p), b01(1 - r)]


def motion_map(u, x, l, y, z, loc=mask_at, prefix=None):
    _, p, r, s, d = digits_of(W.Z, l)
    return shear_map(u, y, z, add(x, p) if prefix is None else prefix, suc(s), d, r, loc)


def lanes(g):
    if g == 0:
        return list(range(4))
    if g == 3:
        return [0, 1]
    return [g - 1]


def destination(g, l):
    return 1 - l % 2 if g == 0 else l


def slot_of(g, i, l):
    if g == 0:
        _, p, r, *_ = digits_of(i, l)
        return wire(wire(i, p), r)
    if g == 3:
        return index(i, l)
    return i


def vertex(g, l, points):
    return points[1 + (l ^ 1)] if g == 0 else points[0]


def motion_places(x, u, points, loc=mask_at):
    return [motion_map(u, x, l, points[0], vertex(0, l, points), loc) for l in range(4)]


def prove():
    x, u, i, y, z, a, b = vs = vv(1105, 7)
    hs = [LT(i, x), LT(z, u)]
    li, lz = map(hyp, hs)
    _, adj, derive = setup_normal()

    def lane(l):
        digits = digits_of(i, l)
        _, p, r, s, d = digits
        j = slot_of(0, i, l)
        high = length(x, 0)
        step = D.discard(i, x, li)
        room = derive(suc(j), high, *[step] * 4, pa(5, num(3 - l)))
        lt = lt_le(at(D.gt, j), room)
        cond = motion_map(u, x, l, y, z)
        src = components(u, z)(index(i, destination(0, l)), a, b)
        target = matrix_term(x, u, 0)(j, y, a, b)
        label = pack(refl(j), eq(add(p, s), W.O), eq(add(r, d), W.O))
        dest = wire(add(add(i, p), suc(s)), d)
        change = eq(index(i, destination(0, l)), dest)
        actual = rw(change, lambda h: components(u, z)(h, a, b), hyp(src))
        part = give(shifted_part(x, u, mask_at, entry, digits, y, a, b), z, lz, pair(hyp(cond), actual))

        def small(t):
            return at(D.gt, W.O) if t == W.O else twice_pos(pa(6))
        body = intro_exists(target, [(i, li), *[(t, small(t)) for t in digits[1:]]], pair(label, part))
        return pair(lt, intros([cond, src], body))
    return gens(vs, intros(hs, pack(*map(lane, range(4)))))


if __name__ == '__main__':
    run(prove)
