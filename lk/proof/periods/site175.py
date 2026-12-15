"""One code covers all words and all periods of a section. Contexts are (word,period)."""
from center_site import *


def external():
    return [*vv(3962, 8), *vv(3972, 7)]


def arguments(fs):
    return fs[:7], fs[7:11], fs[11:15]


def image_test(fields, idx, params):
    h, b, m, J, Q, Y, j = fields
    n0, m0, H, x = idx
    M, A, loc = site(h, b, Q, Y, *idx)
    q, K, D0, A, N, T = dimensions(h, b, Q)
    w = rep(q, 15)
    mark = section(*fields, *params)
    u = V(1844)

    def see(a, z, t):
        return view(A, N, a, z, t)

    def step(p, a, l, z, t):
        return machine(q, b, p, a, l, z, t)

    def hit(p, r, y):
        return Bex(u, M, AND(mark(u), outcome(K, N, M, p, r, y, u, see, step)))

    @cache
    def test(i, period, y):
        return low_word(period, i, lambda p, r: hit(p, r, y))
    return M, w, loc, test


def oracle_at(fs):
    _, _, loc, test = image_test(*arguments(fs))

    @cache
    def edit(t, v):
        tag, args = locate(t)
        if tag == 4 and len(args) == 1:
            return loc(args[0], v)
        if tag == 236 and len(args) == 3 and v == W.Z:
            return test(*args)
        return R(t, v)
    return edit


def prove():
    fs = external()
    return gens(fs, expand.copy('uniform175', oracle_at(fs), lambda j: j + 1190 if 2796 <= j <= 2798 else j))


if __name__ == '__main__':
    run(prove)
