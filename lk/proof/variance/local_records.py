"""Simultaneous vertex witnesses from the count step, exact leaves and centered readings."""
from all_means import *


def stage_hs(site):
    return [*site.site_hs(), site.info[5].f, site.steps.f, site.selected.f]


def stage_periods(site, d):
    time, flags, seq = clock_data(site.h, d)
    right0 = hyp(flags[1])
    weight = lt_le(pa(6), setup_normal()[2](W.O, num(16), pa(5, num(15))))
    left0 = le_le(D.factor(weight, seq[0]), right0)
    return time, flags, [(p, under(le)) for p, le in zip(seq, [left0, right0])]


def scaled_law(s, xs, raw):
    after, before, *moves = xs
    norm = setup_normal([s])[0]
    lhs = mul(num(16), mul(s, after))
    rhs = add(mul(num(8), mul(s, before)), total([mul(s, v) for v in moves]))
    eq0 = lift(raw, lambda v: mul(s, v))
    a, b = D.data(eq0)
    return combine(norm(lhs, a), eq0, norm(b, rhs))


def prove(means):
    setup_arrays()
    fs = family_vars()
    site = Site(fs)
    d = time_var()
    hs = stage_hs(site)
    time, flags, seq = stage_periods(site, d)
    step = (d, hyp(LT(*time)))
    gates = list(map(hyp, flags))
    _, available = split(law(means, *fs, *map(hyp, site.site_hs()), site.words))
    full = [split(inst(available, *period), 6) for period in seq]
    roots = law(site.moments, *step, *gates)
    _, _, paired = split(roots, 3)
    r, t = vv(2485, 2)
    x, u, c = site.x, site.u, site.c
    A, B = [site.tree(p) for p, _ in seq]
    nodes = ran([r, t], suc(c))
    imposed = [A(site.n, W.Z, r), B(site.n, W.Z, t)]
    record = apply(many(paired, *slots0(nodes)), *map(hyp, imposed))
    motion = split(record, 4)[-1]
    y, *neighbors = vertices = vv(2613, 9)
    ly = hyp(LT(y, u))
    next0 = split(inst(hyp(site.info[5].f), y, ly), 8)
    steps = hyp(site.steps.f)
    query = local_witness(x, u, c, r, t, site.eps, site.loc, A, B, site.frame)
    target = inst(hyp(query), y, ly).f

    def moved(limits, edges):
        positions = [(y, ly), *zip(neighbors, limits)]
        for edge, expected in zip(edges, edge_words(x, u, vertices, site.loc)):
            distinguish(edge.f, expected)
        ready = apply(many(steps, step, *positions), *gates, *edges)
        *found, law0 = split(ready, 11)
        joint, estimate = split(apply(many(motion, *positions), *edges))
        values = vv(870, 10)
        v = aux_vars()

        def counts(lengths, proofs):
            slots = list(zip(values, lengths))
            raw = proj(apply(many(law0, *slots), *proofs), 0)
            combined = apply(many(estimate, *slots), *proofs)
            # Counts are listed as next, current, then eight old neighbors.
            reads = []
            for j, (point, val, proof) in enumerate(zip([positions[0], *positions], slots, proofs)):
                bottom = full[int(j == 0)][-1]
                retrieve = proj(inst(bottom, *point), 1)
                reads.append(split(law(retrieve, *val, proof)))
            readings = [reads[1], reads[0], *reads[2:]]
            vals = [mul(site.s, a) for a in [values[1], values[0], *values[2:]]]

            def collect(*args):
                *ls, observations = args
                first = apply(many(combined, *zip(v, ls)), observations)
                price = split(first, 3)[1]
                equality = distribute_right(site.s, site.s, values[1])
                approx = rw(equality, lambda g: AND(*residual(base_vars(v), g, twice(r), site.eps)), price)
                exact = scaled_law(site.s, values, raw)
                data = pack(*[pr for bound, pr in readings], *edges, observations, *split(approx), exact)
                test = local_data(x, u, c, r, t, site.eps, vertices, vals, v, site.loc, A, B, site.frame)
                distinguish(data.f, conj(*test))
                selected = [*positions[1:], *zip(vals, [p for p, g in readings]), *zip(v, ls)]
                return intro_exists(target, selected, data)
            return wrap_ex(joint, v, collect)
        return choose_all(list(zip(values, found)), counts)
    point = choose_all([(z, proj(p, 0)) for z, p in zip(neighbors, next0)], moved)
    result = intro_all([(y, u)], point)
    distinguish(result.f, query)
    data = intro_all(nodes, intros(imposed, result))
    return gens(fs, intros(hs, intro_all([time], intros(flags, data))))


if __name__ == '__main__':
    certify(prove)
