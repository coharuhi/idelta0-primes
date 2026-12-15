"""One representative, chosen before quantifying over probes, obeys the projection and size laws."""
from geometry import *
from probe_action import follows


def prove(edges, global0, projection, update):
    K, N, m, M, l, u, y, z, t = vv(2025, 9)
    hs = [dy(N), dy(M), dy(m), LE(mul(m, m), K)]
    dn, dm, dsmall, room = map(hyp, hs)
    lt0 = [LT(y, M), action(M, l, y, u), LT(z, N), LE(cube_band(z), N), residue(M, z, u)]
    ly, hit, lz, fit, seen = map(hyp, lt0)
    capacity = cube_band(z)
    choices = proj(law(edges, M, dm, y), 1)
    lifts = law(global0, N, z, dn, fit)
    project = law(projection, M, z, t, u, y, dm, ly, seen)
    exists = Bex(t, capacity, AND(residue(M, t, y), exact_letter(l, z, t)))

    def branch0(k, record):
        forward = use(by_move(hit, k), record)
        back = law(split(by_move(choices, k), 3)[2], u, forward)

        def take(lt, value):
            at_y = apply(by_move(project, k), value, back)
            code = dispatch(l, k, record, value, lambda i: exact(i, z, t))
            return give(exists, t, lt, pair(at_y, code))
        return get(by_move(lifts, k), t, take)
    out = Bex(t, capacity, AND(residue(M, t, y), follows(K, N, m, l, z, t)))

    def transfer(lt, p):
        rem0, letter = split(p)
        tagged = law(update, K, N, m, l, z, t, dn, dsmall, room, lz, lt_le(lt, fit), letter)
        return give(out, t, lt, pair(rem0, tagged))
    proof = get(classify(l, branch0), t, transfer)
    return gens([K, N, m, M], intros(hs, gens([l, u, y, z], intros(lt0, proof))))


if __name__ == '__main__':
    certify(prove)
