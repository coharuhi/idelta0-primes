"""Supply the 52 bounded witnesses and all 27 signed leaf identities of the old one-step proof."""
from walk_supply import *


def signed_leaf(i, pair0):
    a, b = vv(1480 + 2 * i, 2)
    left, right = split(pair0)
    (_, A), (_, B) = [W.expr[-s.f][1:] for s in (left, right)]
    # Read the cap, node and value from each unsigned identity.
    def use0(f, x):
        (_, i, g) = W.expr[-f.f]
        _, neg, h = W.expr[-g]
        limit = W.sub(-neg, i, x)
        raw = -W.sub(W.expr[h][1], i, x)
        return (x, D.data(hyp(limit))[1]), raw, law(f, x, hyp(limit), hyp(raw))
    l, h, first = use0(left, a)
    r, j, second = use0(right, b)
    p, q = D.data(first)[1], D.data(second)[1]
    result = combine(P.both(first, flip(second), add), pa(3, p, b))
    return intro_all([l, r], intros([h, j], result))


def witnesses(x, c, values, r, t, v, limits, roots, small):
    goal = margin(x, c)
    norm, adj, derive = setup_normal()
    l0, l1, *rest = [last_le(h) for h in limits]
    lr, lt = map(last_le, roots)
    low = values[0]

    def bound(amount, proof):
        high = D.data(proof)[0]
        caps = [twice(c), mul(x, c), mul(x, cell(c)), c]
        rest = caps.copy()
        rest.remove(high)
        le = derive(amount, goal, proof, *[pa(5, f) for f in rest])
        return amount, under(le)

    def twice0(val, proof):
        return bound(twice(val), plus_bounds(proof, proof))

    def centered(i):
        j = 1 + value_index(i)
        return [twice0(values[j], rest[j - 2]), twice0(r, lr)]
    source = [bound(a, last_le(b)) for a, b in small]
    return [twice0(low, l0), twice0(r, lr), *source[:8], *[t for i in range(4) for t in centered(i)],
             *source[8:], *[t for i in range(4, 8) for t in centered(i)], twice0(values[1], l1), twice0(t, lt)]


def scalar_proof(vs, materials, required):
    q, x, u, c, e, r, t, D0, f, outer, eps = vs
    points = vv(2613, 9)
    y = points[0]
    ly = hyp(LT(y, u))
    inputs = vv(1570, 10)
    a0, a1, *others = inputs
    v = aux_vars()
    roots = list(map(hyp, conditioned(*vs)[-1]))
    lr, lt, old, new = roots
    pos = ran(points, u)
    vals = ran(inputs, suc(c))
    readings0 = moved_sizes(x, c, v)
    index = [*pos[1:], *vals, *readings0]
    conditions = local_data(x, u, c, r, t, eps, points, inputs, v)
    record = local_witness(x, u, c, r, t, eps)
    target = inst(hyp(required), y, ly).f
    cells, prev, next0, paths, cross = split(materials, 5)

    def take(*ar):
        *ls, body0 = ar
        raw = split(body0, len(conditions))
        assert [p.f for p in raw] == conditions
        entries, edges = raw[:10], raw[10:18]
        flags, L, H, recurrence = raw[-4:]
        ps = [(y, ly), *zip(points[1:], ls[:8])]
        limits = ls[8:18]
        bounds = list(zip(inputs, limits))
        small = list(zip(v, ls[18:]))
        assignment = witnesses(x, c, inputs, r, t, v, limits, [lr, lt], small)
        # Extract the desired four guards and 27 equalities under these witnesses.
        goal = target
        for val, pr in assignment:
            _, i, g = W.expr[goal]
            goal = parts(W.sub(g, i, val), 2)[1]
        desired = parts(goal, 31)
        norm, adj, derive = setup_normal()
        low, high = last_le(limits[0]), last_le(lr)
        fee = adj(plus_bounds(plus_bounds(low, low), plus_bounds(high, high)), add(twice(a0), twice(r)), mul(num(4), c))
        lhs, rhs = D.data(hyp(desired[3]))
        first, second = D.data(recurrence)
        jump = lift(recurrence, twice)
        # Subtract the same sixteen copies of the old center on both sides.
        delta = mul(num(32), add(t, r))
        link = combine(norm(lhs, add(twice(first), delta)), lift(jump, lambda z: add(z, delta)), norm(add(twice(second), delta), rhs))
        out = [L, H, fee, link]
        # Variance and the affine change of center.
        old0 = apply(many(prev, ps[0], bounds[0]), old, entries[0])
        new0 = apply(many(next0, ps[0], bounds[1]), new, entries[1])
        out.extend([signed_leaf(0, old0), signed_leaf(1, new0)])
        h, k = vv(1484, 2)
        cap = suc(cross_bounds(c, e, D0)[0])
        forms = [changed(c, D0, r, t, s)(W.Z, y, w) for s, w in enumerate((h, k))]
        sizes0 = ran([h, k], cap)
        value = apply(many(cross, ps[0], bounds[1], *slots0(sizes0)), entries[1], *map(hyp, forms))
        out.append(intro_all(sizes0, intros(forms, value)))
        body = apply(many(paths, *ps, bounds[0], *bounds[2:], *small), old, entries[0], *entries[2:], *edges, flags)
        for i, p in enumerate(split(body, 8)):
            out.extend(signed_leaf(3 + 2 * i + j, d) for j, d in enumerate(split(p)))
        arguments = [edges[i] for i in (1, 0, 3, 2)] + list(split(flags, 9)[:5])
        matrix = apply(many(cells, *ps[:5], *small), *arguments)
        for g, group in enumerate(split(matrix, 4)):
            col = split(group, 4)
            for j in range(2):
                k = 2 * (j ^ (g == 3))
                out.append(signed_leaf(19 + 2 * g + j, pair(*col[k:k + 2])))
        assert len(out) == 31
        for i, (p, f) in enumerate(zip(out, desired)):
            if p.f != f:
                print('at scalar clause', i, flush=True)
            distinguish(p.f, f)
        return intro_exists(target, assignment, pack(*out))
    scalars = intro_all([pos[0]], wrap_ex(inst(hyp(record), y, ly), [p for p, b in index], take))
    y0 = V(3303)
    result = intro_all([(y0, u)], inst(scalars, y0, hyp(LT(y0, u))))
    distinguish(result.f, required)
    return result


def prove(given):
    setup_arrays()
    vs = parameters0()
    q, x, u, c, e, r, t, D0, f, outer, eps = vs
    hs = received(*vs)
    theory = walk_at(hyp(statement('walk_instance')), *vs)
    required, _ = premise_list(theory)
    price, rows, leaves = split(law(given, *frame(), *vs, *map(hyp, hs)), 3)
    cases0 = split(rows, len(required) - 1)
    final = scalar_proof(vs, leaves, required[-2])
    end = pack(*cases0[:-1], final, cases0[-1])
    record = local_witness(x, u, c, r, t, eps)
    return gens([*frame(), *vs], intros([*hs, record], pair(price, end)))


if __name__ == '__main__':
    certify(prove)
