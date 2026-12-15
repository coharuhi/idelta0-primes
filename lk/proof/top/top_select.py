"""One fixed arithmetic design suffices for every test and every legal smaller width."""
from top_oracle import *
from top_prepare import inputs


def prepared_vars():
    fs, idx = data_fields()
    xs = program_vars()
    return [*xs[:14], *idx, *xs[14:]]


def prepared_body():
    fields, idx = data_fields()
    p = law(hyp(statement('top_prepare')), *fields, *map(hyp, outer_hs(*fields)))
    for x in prepared_vars():
        assert W.expr[p.f][:2] == ('E', x)
        p = hyp(W.expr[p.f][2])
    return p


def core_condition():
    _, x, g = W.expr[-statement('top_oracle')]
    t = at(hyp(statement('top_oracle')), *reserved())
    return W.All(reserved(), -W.expr[t.f][1])


def prove(oracle):
    setup_arrays()
    fields, idx = data_fields()
    h, b, m, J, Q = fields
    n0, m0, H1, n = idx
    axioms = prepared_body()
    table, pu, numerical = split(axioms, 3)
    *clock, pos, each, same, diff, cover = split(table, 11)
    M, A, loc = site(h, b, Q, Q, *idx)
    args = params(fields, idx)
    A, N, F = arithmetic(*args)
    core = hyp(core_condition())
    full = law(oracle, *args, at(core, *args), *inputs(fields, idx))
    for p in [*split(numerical, 71), proj(clock[-1], 0), each, same, diff, cover]:
        distinguish(-W.expr[full.f][1], p.f)
        full = use(full, p)
    code = V(2904)
    cnt, body0 = parts(W.expr[full.f][2], 2)
    cap = W.expr[cnt][2]
    s = rep(radix(up(h)), 6)

    def take(lc, proof):
        group = law(proof, W.Z, pu, W.Z, pu)
        return give(Bex(code, cap, group.f), code, lc, group)
    selected = get(full, code, take)
    rec = tree_graph(hyp(parts(W.expr[selected.f][2], 2)[1]), n, M)

    @cache
    def T(c, i, y, v):
        return W.sub(rec(i, y, v), code, c)

    @cache
    def install(x, v):
        tag, args = locate(x)
        if tag == 334 and len(args) == 3:
            return T(*args, v)
        if tag == 330 and len(args) == 1:
            return flag(*args)
        return F(x, v)
    relation = expand.copy('select_blocks', install)
    ready = law(relation, N, A, n, M, s, twice(W.O), cap, *clock)
    target = -W.expr[ready.f][1]
    selected = get(selected, code, lambda lc, p: give(target, code, lc, p))
    distinguish(-W.expr[ready.f][1], selected.f)
    result = use(ready, selected)
    u = V(852)
    node = canonical(n, M, s, twice(W.O), loc, T, flag, cap)
    distinguish(result.f, W.A(u, IF(LE(u, M), block_formula(node, u, s, twice(W.O), flag))))
    return intro(core.f, gens([h, b, Q, *prepared_vars()], intro(axioms.f, result)))


if __name__ == '__main__':
    certify(prove)
