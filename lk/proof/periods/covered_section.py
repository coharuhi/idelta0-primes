"""One layout and eight permutations work simultaneously for all actual sections."""
from covered_layout import *


def prove(layout0, finite, counts):
    h, b, m, J, Q, y, j = fields = vv(2217, 7)
    hs = actual_hs(*fields)
    q = radix(up(h))
    idx = layout_vars(h, b, Q)
    n, m0, H1, x = [t for t, _ in idx]
    args = [h, b, Q, y, n, m0, H1, x]
    M, A0, loc = site(*args)
    layout0 = law(layout0, *fields, *map(hyp, hs))
    slots = [hyp(LT(a, bound)) for a, bound in idx]
    data = layout_data(*args)
    links = edges_at(*args)
    body = hyp(AND(certificate(*args), conj(*data, links)))
    top, each, one, diff, match = split(proj(body, 1), 5)

    def step(k, z, t):
        return old_move(k, M, x, z, t, loc)

    def link(k, z, t):
        return split(at(match, z, t), 8)[k - 8]
    z, t, u = vv(2250, 3)
    known = proj(law(finite, M, proj(top, 0), z), 1)

    def motion(k):
        have, single, inv = split(by_move(known, k), 3)

        def take(lt, p):
            return give(Bex(t, M, step(k, z, t)), t, lt, use(proj(link(k, z, t), 1), p))
        exists = get(have, t, take)
        p0, p1 = map(hyp, [step(k, z, t), step(k, z, u)])
        g0 = use(proj(link(k, z, t), 0), p0)
        g1 = use(proj(link(k, z, u), 0), p1)
        slots = [(t, M), (u, M)]
        eq0 = law(single, t, u, hyp(LT(t, M)), hyp(LT(u, M)), g0, g1)
        same = intro_all(slots, intros([p0.f, p1.f], eq0))
        back = use(proj(link(k, t, z), 1), law(inv, t, g0))
        return pack(exists, same, intro_all([(t, M)], intro(p0.f, back)))
    valid = intro_all([(z, M)], pack(*(motion(k) for k in range(8, 16))))
    p, r, i, c = params = vv(2067, 4)
    ends, steps = split(law(counts, *fields, *params, *map(hyp, hs[:-1])))
    d, z, *neighbors = vv(2612, 10)
    points = [(d, suc(rep(q, 13))), (z, M), *[(v, M) for v in neighbors]]
    flags = [dy(d), LE(mul(num(16), rep(d, 2)), rep(q, 15))]
    gates = [step(k, z, v) for k, v in enumerate(neighbors, 8)]
    given = [use(proj(link(k, z, v), 0), hyp(gates[k - 8])) for k, v in enumerate(neighbors, 8)]
    result = apply(many(steps, *slots0(points)), *map(hyp, flags), *given)
    concrete = intro_all(points, intros([*flags, *gates], result))
    main0 = gens(params, pair(ends, concrete))
    value = pair(proj(body, 0), pack(top, each, one, diff, valid, main0))
    goal = nested(idx, value.f)
    terms = [t for (a, b), s in zip(idx, slots) for t in (a, s)]
    supplied = witness(goal, *terms, value)

    def finish(*info):
        assert info[-1].f == body.f
        return apply(intros([*[s.f for s in slots], body.f], supplied), *info)
    return gens(fields, intros(hs, wrap_ex(layout0, [n, m0, H1, x], finish)))


if __name__ == '__main__':
    certify(prove)
