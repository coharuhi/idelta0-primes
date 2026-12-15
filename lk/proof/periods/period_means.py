"""Use the same bounded formula and code for both summed trees at every step."""
from period_nodes import *
from raised import grow_le


def period_graph(source, n, M, w):
    i, k, y, v, period = V(2390), V(2391), V(2392), V(2396), V(978)
    bare = get_graph(source, n, M, w)(period, i, k, y, v)
    for x in vv(3950, 5):
        _, var, content = W.expr[bare]
        assert var == x
        bare = parts(content, 3)[2]
    return protect(lambda *args: bare)


def clock_data(h, d):
    q = radix(up(h))
    w = rep(q, 15)
    p = rep(d, 2)
    return (d, suc(rep(q, 13))), [dy(d), LE(mul(num(16), p), w)], [p, mul(num(16), p)]


def stream(fields, idx, params, d, old, guards):
    h, b, m, J, Q, Y, j = fields
    n0, m0, H, x = idx
    M, w, loc, test = image_test(fields, idx, params)
    n = row(x)
    q = radix(up(h))
    s, e = rep(q, 6), twice(W.O)
    *given, end, each, same, diff, full = guards
    pq = proj(given[9], 0)
    fit = grow_le(lt_le(pq, grow_le(pq, 6)), 10)
    depth = proj(proj(end, 1), 0)
    frame0 = split(law(previous('site_frame'), *fields, x, s, *given, depth, fit), 12)
    time, time_flags, periods = clock_data(h, d)
    right0 = hyp(time_flags[1])
    weight = lt_le(pa(6), setup_normal()[2](W.O, num(16), pa(5, num(15))))
    left0 = le_le(D.factor(weight, periods[0]), right0)
    T = period_graph(old, n, M, w)

    @cache
    def edit(t, v):
        tag, args = locate(t)
        if tag == 4 and len(args) == 1:
            return loc(*args, v)
        if tag in (230, 233) and len(args) == 2:
            return test(args[0], periods[int(tag == 233)], args[1])
        if tag in (231, 234) and len(args) == 3:
            return T(periods[int(tag == 234)], *args, v)
        return R(t, v)
    raw = expand.copy('motion_inputs', edit)
    print('installed', W.total_lines, len(W.expr), flush=True)
    instance = at(raw, *scale(h, b, m), x, M, w, s, e)
    trees = [inst(old, P, under(le)) for P, le in zip(periods, [left0, right0])]
    for inp in [proj(end, 0), each, same, diff, *frame0, *trees]:
        distinguish(-W.expr[instance.f][1], inp.f)
        instance = use(instance, inp)
    return intro_all([time], intros(time_flags, instance))


def prove(given):
    setup_arrays()
    fields, idx, params, options = coordinates()
    hs = site_assumptions(fields, idx)
    guards = list(map(hyp, hs))
    proof = law(given, *fields, *idx, *params, *guards)

    def take(old):
        means = stream(fields, idx, params, options[0], old, guards)
        return pair(old, means)
    out = open_codes(proof, take)
    return gens([*fields, *idx, *params], intros(hs, out))


if __name__ == '__main__':
    certify(prove)
