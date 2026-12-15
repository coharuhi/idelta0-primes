"""One and the same arithmetic table supplies all 26 indicator families, uniformly in P."""
from select_question import *
from test_bank import transfer_indicator


def read_all(site):
    selected = law(hyp(statement('all_questions')), *site.fs, *map(hyp, site.site_hs()))
    return code_body(selected, bank_vars())


def matrix_at_period(bank, P):
    return lambda g: lambda side, k, y, i, j, t, v: bank(P, role(2 * g + side), i, j, t, k, y, v)


def path_at_period(bank, P):
    return lambda l, side, j, k, y, t, v: bank(P, role(8 + 2 * l + side), W.Z, j, t, k, y, v)


def supplied(site, bank, P):
    u, x, q, c, D0, f = site.u, site.x, site.q, site.c, site.D, site.f
    T = site.tree(P)
    return [*matrix_questions(x, u, c, D0, f, site.loc, T, matrix_at_period(bank, P)),
            *input_stream(q, x, u, c, D0, f, site.loc, T, path_at_period(bank, P), site.frame)]


def arithmetic(site):
    return [LE(num(14), site.h), LE(num(12), site.q), LT(site.n, rep(site.q, 3))]


def prove():
    fs = family_vars()
    site = Site(fs)
    table = read_all(site)
    bank = site.bank(table)
    p = V(976)
    ip = (p, suc(site.w))
    hs = arithmetic(site)
    x, q, c, F, f = site.x, site.q, site.c, site.D, site.f
    space = law(previous('test_space'), site.h, x, *map(hyp, hs))
    hi, limit, cut, wk, *others = split(space, 43)
    grid, paths, kinds = others[:4], others[4:13], others[13:]
    top = le_lt(last_le(hyp(LT(*ip))), wk)
    z = le_lt(pa(5, site.w), wk)
    match = at(previous('select_question'), *fs, p)
    t, y, v = V(3402), V(2392), V(2396)
    coords = [(y, site.u), (v, suc(F))]

    def row0(a, i, j, li, lj, lt):
        instance = law(table, p, top, role(a), kinds[a], i, li, j, lj, t, lt)
        *old, leaf = split(instance, 5)
        entry0 = bank(p, role(a), i, j, t, W.Z, y, v)
        proof = apply(many(leaf, *slots0(coords)), hyp(entry0))
        equiv = split(at(match, i, j, t, y), 26)[a]
        data = transfer_indicator(proof, equiv)
        return pack(*old, intro_all(coords, intro(entry0, data)))

    def matrix(a):
        i, j = V(856), V(857)
        b = length(x, a // 2)
        args = [(i, b), (j, b), (t, cell(c))]
        li, lj, lt = map(lambda pair: hyp(LT(*pair)), args)
        le = grid[a // 2]
        row = row0(a, i, j, lt_le(li, le), lt_le(lj, le), lt_le(lt, le_le(cut, limit)))
        return intro_all(args, row)

    def path(a):
        j = V(1701)
        b = suc(path_length(x, a))
        lj = lt_le(hyp(LT(j, b)), paths[a])

        def side(s):
            lt = lt_le(hyp(LT(t, site.L)), limit)
            return intro_all([(t, site.L)], row0(8 + 2 * a + s, W.Z, j, z, lj, lt))
        return intro_all([(j, b)], pair(side(0), side(1)))
    out = [*map(matrix, range(8)), *map(path, range(9))]
    for value, target in zip(out, supplied(site, bank, p)):
        distinguish(value.f, target)
    universal = intro_all([ip], pack(*out))
    return gens([*fs, *bank_vars()], intros([*hs, table.f], universal))


if __name__ == '__main__':
    run(prove)
