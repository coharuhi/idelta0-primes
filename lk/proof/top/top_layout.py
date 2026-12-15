"""Restrict a numbered dyadic clock at the last scale, retaining every mask."""
from block_clock import *
from locations import covers, smalltree


def top_hs(N, A, n, M):
    return [*clock_terms(N, A, n, M), LT(W.O, M)]


def prove():
    N, A, n, M = fs = vv(845, 4)
    hs = top_hs(*fs)
    unit, total, once, step, size, end, big = map(hyp, hs)
    loc = lambda i, t: position(A, i, t)
    _, ln, _ = split(end, 3)
    pa0 = le_lt(pa(5, n), ln)
    base = [pa0, unit, total, once, step]
    full, order = split(law(previous('index_order'), N, A, *base))
    cells, less = split(law(full, M, under(size), n, ln, end))
    pos = law(less, W.O, big, W.Z, pa0, Y.dy_one(), unit)
    k, l, i, j = vv(3055, 4)
    lk, li, lj = map(hyp, [LT(k, n), LT(i, M), LT(j, M)])

    def take(lt, p):
        return give(Bex(i, M, AND(dy(i), loc(k, i))), i, lt, pair(proj(p, 0), p))
    each = intro_all([(k, n)], get(inst(cells, k, lk), i, take))

    def cap(p):
        return under(weak_lt(lt_le(p, size)))
    a, b = hyp(loc(k, i)), hyp(loc(k, j))
    lk0 = lt_trans(lk, ln)

    def opp(x, y, lx, ly, ax, ay, s):
        eq0 = law(order, x, cap(lx), y, cap(ly), k, lk0, k, lk0, ax, ay)
        return reject(use(proj(eq0, 0), s), EQ(i, j))
    same = tri(i, j, lambda s: opp(i, j, li, lj, a, b, s), lambda e: e, lambda s: opp(j, i, lj, li, b, a, s))
    single = intro_all([(k, n), (i, M), (j, M)], intros([a.f, b.f], same))
    c = hyp(loc(l, i))
    equal = law(once, i, cap(li), k, lk0, l, split(c, 3)[1], split(a, 3)[2], split(c, 3)[2])
    unique = intro_all([(k, n), (l, n), (i, M)], intros([a.f, c.f], equal))
    cover = law(previous('mask_cover'), N, A, M, n, *base, size, end)
    out = pack(pos, each, single, unique, cover)
    assert out.f == conj(LT(W.Z, n), *layout(M, n, loc), covers(n, M, loc))
    return gens(fs, intros(hs, out))


if __name__ == '__main__':
    run(prove)
