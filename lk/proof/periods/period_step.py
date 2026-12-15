"""A single code for every step and word. Discharge both family guards at scale q^64."""
from period_means import *


def prove(energy, means, numbers):
    setup_arrays()
    fields, idx, params, options = coordinates()
    h, b, m, J, Q, Y, j = fields
    n0, m0, H, x = idx
    d, s, e, key = options
    q = radix(up(h))
    slots = layout_vars(h, b, Q)
    M, w, loc, test = image_test(fields, idx, params)
    s, e = rep(q, 6), twice(W.O)
    assumptions = actual_hs(*fields)
    known = law(energy, *fields, *map(hyp, assumptions))

    def take(*ar):
        *bounds, source0 = ar
        extra, active = split(source0)
        *pre, valid, info = split(active, 6)
        depth = proj(proj(pre[0], 1), 0)
        prices = law(numbers, *fields, x, *map(hyp, assumptions), depth)
        ends, steps = split(at(info, *params))
        z, *neighbors = points = vv(2613, 9)
        vertices = ran(points, M)
        time = (d, suc(rep(q, 13)))
        conditions, _ = body(steps.f, [time, *vertices], 10)
        time0, edges = conditions[:2], conditions[2:]
        stage = apply(many(steps, *slots0([time, *vertices])), *map(hyp, conditions))
        *counts, last = split(stage, 11)
        values = vv(870, 10)
        readings0 = ran(values, suc(mul(w, W.O)))
        tests, _ = body(last.f, readings0, 10)
        raw, point = split(apply(many(last, *slots0(readings0)), *map(hyp, tests)))
        supplied = law(means, *fields, *idx, *params, *map(hyp, assumptions), *pre, extra)

        def computed(code):
            all_nodes, stream0 = split(code)
            roots0 = law(stream0, d, hyp(LT(*time)), *map(hyp, time0))
            T = period_graph(all_nodes, row(x), M, w)
            tree = lambda i, k, y, v: T(rep(d, 2), i, k, y, v)
            first, second, proofs = split(roots0, 3)
            r, t = vv(2485, 2)
            c = mul(w, s)
            roots = ran([r, t], suc(c))
            root_hs, _ = body(proofs.f, roots, 2)
            data, unique, cross, motion = split(apply(many(proofs, *slots0(roots)), *map(hyp, root_hs)), 4)
            joint, price = split(apply(many(motion, *slots0(vertices)), *map(hyp, edges[4:])))
            v = aux_vars()
            idx0 = moved_sizes(x, c, v)
            witness0 = hyp(conj(*motion_tests(x, M, w, s, points, v, loc, tree, scale(h, b, m))))
            estimate = apply(many(price, (values[1], hyp(LT(*readings0[1]))), *slots0(idx0)), hyp(tests[1]), witness0)
            relation, condition = split(at(point, twice(s), twice(r), twice(t), *v, epsilon(x, w, e)))
            actual = apply(condition, *split(estimate))
            closed = intro_all(idx0, intro(witness0.f, pack(relation, estimate, actual)))
            all_vals = intro_all(readings0, intros(tests, closed))
            linked = intro_all(vertices, intros(edges, pair(joint, all_vals)))
            per_root = intro_all(roots, intros(root_hs, pack(data, unique, cross, linked)))
            main0 = pack(first, second, per_root)
            append = intro_all([time], intros(time0, main0))
            return pair(all_nodes, append)
        concrete = open_codes(supplied, computed)
        entire = pack(extra, *pre, valid, prices, gens(params, pack(ends, steps, concrete)))
        return join_ex(slots, entire, *bounds)
    out = wrap_ex(known, idx, take)
    return gens(fields, intros(assumptions, out))


if __name__ == '__main__':
    certify(prove)
