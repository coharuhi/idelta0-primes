"""Install the centered witnesses into the start and end of all eight paths, and the variance."""
from motion_paths import *


def edge_words(x, u, points, loc=mask_at):
    y, *neighbors = points
    return [*[motion_map(u, x, i ^ 1, y, neighbors[i], loc) for i in range(4)],
            *[lower_flip(u, i, y, neighbors[4 + i], loc) for i in range(4)]]


def observed(x, u, c, points, v, loc=mask_at, A=entry, frm=None):
    y, *neighbors = points
    return conj(*observations(x, u, c, points, v, loc, A, frm),
             *[components(u, neighbors[i + 4], loc, A)(num(i), v[25 + 2 * i], v[24 + 2 * i]) for i in range(4)])


def value_index(i):
    return 1 + (i ^ 1) if i < 4 else 1 + i


def proof_value(q, x, u, c, D0, i, s, j, y, a, v, path, bounds, sample, lv, ly, lz, gate):
    Q = cut_limit(q, c)
    cap = suc(mul(Q, D0))

    def node(t):
        return path_node(q, c, D0, i, s, j, W.Z, y, t)
    pos = (a, lv)
    leaf = split(proj(path, s), 4)[-1]
    result = apply(many(leaf, (y, ly), (D.data(lz)[0], lz), *zip(v, bounds), pos), gate, sample, hyp(node(a)))
    distinguish(result.f, EQ(a, mul(D0, amount(i, s, v))))
    return intro_all([(a, cap)], intro(node(a), result))


def prove(paths0):
    setup_arrays()
    q, x, u, c, e, r, D0, f = vs = vv(1470, 8)
    hs = motion_hs(*vs)
    legal, coherence0 = split(law(paths0, *frame(), *vs, *map(hyp, hs)))
    price, full, *paths = split(legal, 11)
    y, *neighbors = points = vv(2613, 9)
    v = aux_vars()
    pos = ran(points, u)
    a = V(1490)
    cap = suc(mul(cut_limit(q, c), D0))
    la = hyp(LT(a, cap))
    small = suc(c)
    inputs = vv(1491, 9)
    entries = ran(inputs, small)
    nodes = [hyp(entry(W.Z, z, t)) for z, t in zip(points, inputs)]
    edges = list(map(hyp, edge_words(x, u, points)))
    all_obs = hyp(observed(x, u, c, points, v))
    start, *moved = split(all_obs, 9)
    idx = moved_sizes(x, c, v)
    values = slots0(idx)
    root = hyp(entry(row(x), W.Z, r))
    lr = hyp(LT(r, small))

    def combine_row(i, path, j, word, gate, target, assumptions):
        z, lz = slots0(pos)[target]
        source, ly = slots0(pos)[word]
        v0, lv0 = slots0(entries)[target]
        # Complete just the unspecified components with a record at the image vertex.
        fresh = vv(1500, 18)

        def take(*ar):
            *limits, data = ar
            _, _, read = split(data, 3)
            pieces = list(split(read, 12))
            list0 = list(zip(fresh[2:], limits[2:]))
            if i < 4:
                offset = 2 * (1 - i % 2)
                for k, rec in enumerate(split(assumptions, 4)):
                    slot = offset + [0, 1, 4, 5][k]
                    src = (8 if k < 2 else 16) + 2 * i + k % 2
                    list0[slot] = values[src]
                    pieces[slot] = rec
            elif i < 8:
                h = i - 4
                list0[8 + 2 * h:10 + 2 * h] = [values[25 + 2 * h], values[24 + 2 * h]]
                pieces[8 + h] = assumptions
            chosen = [(v0, lv0), (r, lr), *list0]
            vals, ls = map(list, zip(*chosen))
            snap = pack(nodes[target], root, pack(*pieces))
            distinguish(snap.f, snapshot(x, u, c, z, vals))
            return pair(*(proof_value(q, x, u, c, D0, i, s, j, source, a, vals, path, ls, snap, la, ly, lz, gate) for s in range(2)))
        return wrap_ex(inst(full, z, lz), fresh, take)
    zero = at(D.zgt, W.Z)
    first, steps = split(paths[8])
    variance = inst(steps, W.Z, zero)
    rules0 = pack(*[pr for block in split(variance) for pr in split(block, 4)[:2]])
    identity = at(first, y)
    bare = combine_row(8, variance, W.Z, 0, identity, 0, None)
    fixed = [root.f, nodes[0].f]
    square = intro_all([pos[0], entries[0]], intros(fixed, bare))

    def pair_at(i):
        first, steps = split(paths[i])
        L = path_length(x, i)
        target = value_index(i)
        front = inst(steps, W.Z, at(D.zgt, L))
        chosen = [slots0(entries)[0], (r, lr), *base_vars(values)]
        vals, ls = map(list, zip(*chosen))
        sample = pack(nodes[0], root, start)
        ly = hyp(LT(y, u))
        left = pair(*(proof_value(q, x, u, c, D0, i, s, W.Z, y, a, vals, front, ls, sample, la, ly, ly, at(first, y)) for s in range(2)))
        end = inst(steps, L, at(D.gt, L))
        gate = edges[target - 1]
        if i >= 4:
            phi = path_vertex(x, u, i, W.O, y, points[target])
            gate = or2(W.expr[phi][1], pair(refl(W.O), gate))
        right = combine_row(i, end, L, 0, gate, target, moved[i])
        return pair(left, right)
    outputs = pack(*map(pair_at, range(8)))
    conditions = [root.f, *[p.f for p in nodes + edges], all_obs.f]
    endpoints = intro_all([*pos, *entries, *idx], intros(conditions, outputs))
    result = pack(price, coherence0, rules0, square, endpoints)
    return gens([*frame(), *vs], intros([*hs, lr.f], result))


if __name__ == '__main__':
    certify(prove)
