"""The S383 section, padded word and numeric layout. Extra table addresses start at 2b."""
from word_data import *
from sized_layout import actual_hs, site, layout_vars, layout_data, radix, up, dimensions, scale, old_move
from section_counts import section
from universal_walk import outcome
from tile_word import low_word
from rank_instance import view, machine


def coordinates():
    return vv(2217, 7), vv(2230, 4), vv(2067, 4), [V(2612), *vv(2565, 3)]


def positions(b, key, P):
    def tree(i, k, y, v):
        address = sums.address(235, [key, P, i, k, y])
        return R(add(twice(b), address), v)
    return tree


def prepare_site(fields, idx, params, d, s, e, key):
    h, b, m, J, Q, Y, j = fields
    n0, m0, H, x = idx
    M, A, loc = site(h, b, Q, Y, *idx)
    q, K, D0, A, N, T = dimensions(h, b, Q)
    w, P0 = rep(q, 15), rep(d, 2)
    periods = [P0, mul(num(16), P0)]
    mark = section(*fields, *params)
    u = V(1844)

    def see(a, z, t):
        return view(A, N, a, z, t)

    def step(p, a, l, z, t):
        return machine(q, b, p, a, l, z, t)

    def hit(p, r, y):
        return Bex(u, M, AND(mark(u), outcome(K, N, M, p, r, y, u, see, step)))

    @cache
    def test(b, i, y):
        return low_word(periods[b], i, lambda p, r: hit(p, r, y))
    trees = [positions(b, key, p) for p in periods]

    def data(i):
        return family(row(x), M, w, s, e, loc, trees[i], lambda a, y: test(i, a, y))
    hs = [*actual_hs(*fields), *layout_data(h, b, Q, Y, *idx), LE(s, K), data(0), data(1)]
    return hs, M, w, loc, test, trees
