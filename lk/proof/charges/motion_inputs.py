"""One simultaneous assignment to every scalar slot, with boundary signs checked at the moved vertices."""
from word_data import *


def prove():
    x, u, w, s, e, r, t = vv(2480, 7)
    hs = two_hs(x, u, w, s, e)
    host = law(previous('walk_centers'), *frame(), x, u, w, s, e, *map(hyp, hs))
    first, second, step = split(host, 3)
    c = mul(w, s)
    roots = ran([r, t], suc(c))
    flags = centers(x, w, s, r, t)
    facts = apply(many(step, *slots0(roots)), *map(hyp, flags))
    data, unique, mixed = split(facts, 3)
    _, _, _, odd, _, read = split(data, 6)
    y, *near = points = vv(2613, 9)
    vertices = ran(points, u)
    ly, *ls = [l for _, l in slots0(vertices)]
    flips = [lower_flip(u, i, y, near[4 + i]) for i in range(4)]
    v = aux_vars()
    idx = moved_sizes(x, c, v)
    basics = base_vars(v)
    collect0 = motion_tests(x, u, w, s, points, v)
    T = aggregate(w, s)

    def take(*raw):
        *bounds, base = raw
        own = split(base, 12)
        assert base.f == collect0[0]
        swapped = []
        for i in range(4):
            k = 8 + 2 * i
            z = near[i + 4]
            target = across(u, num(i), y, z)
            d = V(2490)
            move = get(hyp(flips[i]), d, lambda ld, info: give(target, d, ld, info))
            ready = many(odd, (num(i), small_head(x, i)), (y, ly), (basics[k], bounds[k]), (basics[k + 1], bounds[k + 1]), (z, ls[4 + i]))
            swapped.append(apply(ready, move, own[8 + i]))

        def shift(i, weights, proofs):
            if i == 4:
                ordered = [*bounds[:8], *[l for row0 in weights for l in row0[:2]],
                         *[l for row0 in weights for l in row0[2:]], *bounds[8:]]
                body = pack(base, *proofs, *swapped)
                assert body.f == conj(*collect0)
                return join_ex(idx, body, *ordered)
            pos = i ^ 1
            j = 2 * i
            h = 2 * (1 - i % 2)
            fresh = vv(2500 + 16 * i, 16)
            fresh[h:h + 2] = v[8 + j:10 + j]
            fresh[4 + h:6 + h] = v[16 + j:18 + j]
            exists = split(inst(read, near[pos], ls[pos]), 4)[1]

            def use_row(*record):
                *ls0, g = record
                entries = split(g, 12)
                get4 = lambda row0: [*row0[h:h + 2], *row0[h + 4:h + 6]]
                return shift(i + 1, weights + [get4(ls0)], proofs + [pack(*get4(entries))])
            return wrap_ex(exists, fresh, use_row)
        return shift(0, [], [])
    _, there, _, estimate = split(inst(read, y, ly), 4)
    joint = wrap_ex(there, basics, take)
    b = V(2491)
    width = suc(mul(w, W.O))
    count0 = count(w, lambda i: hit(i, y), b)
    vals = hyp(conj(*collect0))
    reduced = apply(many(estimate, (b, hyp(LT(b, width))), *slots0(sizes(x, c, basics))), hyp(count0), proj(vals, 0))
    price = intro_all([(b, width), *idx], intros([count0, vals.f], reduced))
    out = intro_all(vertices, intros(flips, pair(joint, price)))
    result = intro_all(roots, intros(flags, pack(data, unique, mixed, out)))
    return gens([*frame(), x, u, w, s, e], intros(hs, pack(first, second, result)))


if __name__ == '__main__':
    run(prove)
