"""One bounded choice per test works at once for every prefix and every block."""
from block_transfer import *
from definitions import Least


def records(code, i, y, v):
    return tagged(334, [code, i, y], v)


def valid_tree(n, M, s, f, loc, T, F):
    return lambda c: smalltree(n, M, s, f, loc, lambda *xs: T(c, *xs), F)


def canonical(n, M, s, f, loc, T, F, cap):
    c, d = V(843), V(3502)
    valid = valid_tree(n, M, s, f, loc, T, F)
    first = AND(valid(c), Ball(d, c, -valid(d)))
    read = blocks(n, loc, lambda *xs: T(c, *xs))
    return lambda t, k, v: Bex(c, cap, AND(first, read(t, k, v)))


def prove():
    N, A, n, M, s, f, cap = fs = vv(845, 7)
    u = V(852)
    loc = lambda i, d: position(A, i, d)
    c, e = V(843), V(844)
    T = lambda *xs: records(e, *xs)
    valid = valid_tree(n, M, s, f, loc, records, flag)
    least = Least(valid)
    dst = canonical(n, M, s, f, loc, records, flag, cap)
    src = blocks(n, loc, T)
    hs = [*clock_terms(N, A, n, M), Bex(c, cap, valid(c))]
    *base, avail = map(hyp, hs)

    def install(x, v):
        tag, args = locate(x)
        if tag == 23 and len(args) == 2:
            return T(*args, v)
        return R(x, v)
    cube = expand.copy('top_blocks', install)

    def fixed(le, p):
        sm = hyp(LE(u, M))
        current = law(cube, N, A, n, M, u, s, f, *base, sm, proj(p, 0))
        t, k, v = vv(1310, 3)
        f0, g0 = src(t, k, v), dst(t, k, v)
        forward = give(g0, e, le, pair(p, hyp(f0)))

        def back(_, data):
            q, val = split(data)
            same = least.single(c, e, q, p)
            return rw(same, lambda a: blocks(n, loc, lambda *xs: records(a, *xs))(t, k, v), val)
        same = equiv(f0, g0, forward, get(hyp(g0), c, back))
        agree = intro_all([(t, suc(u)), (k, u), (v, suc(s))], intros([dy(t), LE(mul(t, suc(k)), u)], same))
        identity = intro_all([(k, u)], equiv(flag(k), flag(k), hyp(flag(k)), hyp(flag(k))))
        out = transfer(current, agree, identity, u, s, f, src, dst, flag, flag)
        return gen(u, intro(sm.f, out))
    chosen = get(least.choose(cap, avail, e), e, fixed)
    return gens(fs, intros(hs, chosen))


if __name__ == '__main__':
    run(prove)
