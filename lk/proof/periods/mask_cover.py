"""Restrict a consecutive numbering at any dyadic endpoint. Keep the surjectivity clause."""
from locations import *
from number_masks import numbering
from index_order import position


def prove():
    N, A, M, n = vv(852, 4)
    d, i = vv(748, 2)
    loc = lambda i, d: position(A, i, d)
    hs = [LT(W.Z, A), *numbering(N, A), LE(M, N), loc(n, M)]
    pa0, unit, total, one, step, limit, end = map(hyp, hs)
    ordered = proj(law(previous('index_order'), N, A, pa0, unit, total, one, step), 0)
    before = proj(law(ordered, M, under(limit), n, split(end, 3)[1], end), 1)
    ld, dd = hyp(LT(d, M)), hyp(dy(d))

    def take(li, t):
        prev = law(before, d, ld, i, li, dd, t)
        return give(Bex(i, n, loc(i, d)), i, prev, pack(dd, li, t))
    small = under(weak_lt(lt_le(ld, limit)))
    result = intro_all([(d, M)], intro(dd.f, get(law(total, d, small, dd), i, take)))
    assert result.f == covers(n, M, loc)
    return gens([N, A, M, n], intros(hs, result))


if __name__ == '__main__':
    run(prove)
