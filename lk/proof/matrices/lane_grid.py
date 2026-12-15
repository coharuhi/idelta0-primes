"""Interior differences in either lane, selecting indices 2(i+2)+b of the original tree."""
from original_grid import *
from lanes import consecutive


def init_lane(path):
    boot_original(path)
    global count, bit0, n, u, comp, cap, e, root, y, I, J, p, s, a, b, two, zero
    u, comp, cap, e, root = OS.u, OS.comp, OS.cap, OS.e, OS.root
    I, J, p, s, a, b = vv(892, 6)
    y = PC.y
    count, bit0 = vv(960, 2)
    zero = W.Z
    two = twice(W.O)
    n = twice(add(count, two))
    PC.q = count


def index(i):
    return add(twice(add(i, two)), bit0)


def family0(i, y, p, s):
    return DD.components(index(i), y, p, s)


def prove():
    host = at(reuse.copy('original_signs'), n, u, comp, e, root)
    pre, host = elims(host, 8)
    exists, one, masks = split(host, 3)
    small = hyp(LE(bit0, W.O))

    def lt(i, li):
        return H(pa(1, n), consecutive(add(i, two), add(count, two), bit0, zero, add_lt(li, two), small))
    li = hyp(LT(I, count))
    total = intro_all([(I, count)], inst(exists, index(I), lt(I, li)))
    unique = intro_all([(I, count)], inst(one, index(I), lt(I, li)))
    x, h = vv(963, 2)
    lx, lh = hyp(LT(x, count)), hyp(LT(h, count))
    neq = hyp(-EQ(h, x))
    same = hyp(EQ(index(h), index(x)))

    def diff(lt0, i, j, eq):
        comp0 = consecutive(add(i, two), add(j, two), bit0, bit0, add_lt(lt0, two), small)
        return H(flip(eq), comp0)
    goal = EQ(h, x)
    eq = tri(h, x, lambda l: absurd(diff(l, h, x, same), pa(15, index(h)), goal),
           lambda f: f, lambda l: absurd(diff(l, x, h, flip(same)), pa(15, index(x)), goal))
    distinct = prove_by_contra(same.f, eq, neq)
    hit = use(many(masks, (index(x), lt(x, lx)), (index(h), lt(h, lh))), distinct)
    data = intro_all([(x, count), (h, count)], intro(neq.f, hit))
    ys = [(V(838), count), (V(3822), count)]
    law = intro_all(ys, many(data, *[(i, hyp(LT(i, t))) for i, t in ys]))
    assert [g.f for g in [total, unique, law]] == [*standard(family0), needed(family0)]
    external = [PC.h, PC.B, PC.U, PC.m, count, PC.c, n, u, comp, PC.unit, PC.e]
    guards, tests, done = install(family0, lambda t: 939 if t == 3301 else t, external, [total, unique, law], pre[0])
    return gens([*external[:6], *external[7:], e, root, bit0], intros([*pre, small.f, *guards[:11], *guards[12:], *tests], done))


if __name__ == '__main__':
    init_lane(sys.argv[1])
    W.finish(prove())
