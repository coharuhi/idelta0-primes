"""Supply the old S213 paths at every period from a single tuple."""
from linear_choice import *
from usable_trees import arithmetic
from test_bank import transfer_indicator


def read_rows(site):
    selected = law(hyp(statement('linear_tests')), *site.fs, *map(hyp, site.site_hs()))
    return code_body(selected, bank_vars())


def linear_bank(T, p):
    return lambda a, j, k, y, t, v: T(p, a, W.Z, j, t, k, y, v)


def prove(space, selection):
    setup_arrays()
    fs = family_vars()
    site = PathSite(fs)
    table = read_rows(site)
    T = site.bank(table)
    p = V(976)
    ip = (p, suc(site.w))
    hs = arithmetic(site)
    high, room, pos, fee, wide, *extra = split(law(space, site.h, site.x, *map(hyp, hs)), 21)
    paths, kinds = extra[:8], extra[8:]
    a = le_lt(last_le(hyp(LT(*ip))), wide)
    z = le_lt(pa(5, site.w), wide)
    j, t, y, v = V(1701), V(3402), V(2392), V(2396)
    coords = [(y, site.u), (v, suc(site.D))]
    comparisons = split(at(selection, *fs, p, j, t, y), 8)

    def take(i):
        idx = [(j, suc(path_length(site.x, i))), (t, site.c)]
        lj, lt = [l for q, l in slots0(idx)]
        facts = law(table, p, a, num(i), kinds[i], W.Z, z, j, lt_le(lj, paths[i]), t, lt_le(lt, room))
        *old, leaf = split(facts, 5)
        entry0 = T(p, num(i), W.Z, j, t, W.Z, y, v)
        proof = apply(many(leaf, *slots0(coords)), hyp(entry0))
        data = transfer_indicator(proof, comparisons[i])
        return intro_all(idx, pack(*old, intro_all(coords, intro(entry0, data))))
    result = list(map(take, range(8)))
    actual = rail_inputs(site.x, site.u, site.c, site.D, site.f, site.loc, site.tree(p), linear_bank(T, p))
    for value, target in zip(result, actual):
        distinguish(value.f, target)
    universal = intro_all([ip], pack(*result))
    return gens([*fs, *bank_vars()], intros([*hs, table.f], pack(high, pos, fee, universal)))


if __name__ == '__main__':
    certify(prove)
