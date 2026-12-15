"""One fixed code on the actual section for every old and new period simultaneously."""
from site175 import *
from site_capacity import size_parameters, request_size
from trees175 import stages0, stages1, stages2, distinguish, smalltree
from covered_layout import certificate


def telescope(p, schedule, fn):
    """Forget auxiliary properties after using them. Retain all live parameters."""
    if not schedule:
        return fn(p)
    var, skip = schedule[0]
    x = V(var)
    assert W.expr[p.f][:2] == ('E', x)

    def enter(data):
        result = telescope(repeat_right(data, skip), schedule[1:], fn)
        if W.masks[abs(result.f)] & W.masks[x]:
            return choose(E(x, result.f), x, result)
        return result
    return unpack(p, x, enter)


def repeat_right(data, k):
    for _ in range(k):
        data = proj(data, 1)
    return data


def site_assumptions(fields, idx):
    h, b, m, J, Q, Y, j = fields
    return [*actual_hs(*fields), *layout_data(h, b, Q, Y, *idx), certificate(h, b, Q, Y, *idx)]


def tree_graph(group, n, M):
    """Read the entry relation below the availability clause of the tree laws."""
    k, y, a = V(2391), V(2392), V(2396)
    _, available = body(parts(group.f, 5)[0], [(k, suc(n)), (y, M)])
    assert W.expr[available][:2] == ('E', a)
    relation = parts(W.expr[available][2], 2)[1]

    @cache
    def T(h, z, x):
        return W.sub(W.sub(W.sub(relation, k, h), y, z), a, x)
    return T


def prove(site_proof, capacity):
    setup_arrays()
    fields, idx, params, _ = coordinates()
    h, b, m, J, Q, Y, j = fields
    x = idx[-1]
    M, w, loc, test = image_test(fields, idx, params)
    n = row(x)
    q = radix(up(h))
    s = rep(q, 6)
    hs = site_assumptions(fields, idx)
    *given, end, each, same, diff, full = map(hyp, hs)
    cover, limit, *laws = split(full, 6)
    instance = at(site_proof, *fields, *idx, *params, request_size(h, b))

    def arithmetic(p):
        _, maximal, rest = split(p, 3)

        def frame0(data):
            info, next0 = split(data)
            initial = split(info, 9)[:4]

            def placed(status):
                cert, _, _, ready = split(status, 4)
                data = split(cert, 17)
                extra = [maximal, *initial, *data[:11], data[13], proj(data[14], 0)]
                inputs = [*given, end, *laws, *extra]
                result = at(capacity, *fields, *idx, *size_parameters())
                for pr in inputs:
                    distinguish(-W.expr[result.f][1], pr.f)
                    result = use(result, pr)
                pos, reach, room, _, price = split(result, 5)
                legal = law(ready, n, pos, reach)

                def choose0(tree):
                    selected = law(tree, M, s, price, proj(end, 0), each, same, diff, cover)
                    code = V(2904)
                    period = V(978)
                    i = V(2390)

                    def close(lc, both):
                        li = hyp(LT(i, w))
                        lp = hyp(LT(period, suc(w)))
                        rule = law(both, i, lt_trans(li, room), period, le_lt(last_le(lp), room))
                        T = tree_graph(rule, n, M)
                        actual = smalltree(n, M, s, twice(W.O), loc, T, lambda y: test(i, period, y))
                        distinguish(rule.f, actual)
                        result = intro_all([(period, suc(w)), (i, w)], rule)
                        return choose(E(code, result.f), code, result)
                    return get(selected, code, close)
                return telescope(legal, [(2412, 1), (2413, 6), *stages2()], choose0)
            return telescope(next0, stages1(), placed)
        return telescope(rest, stages0(), frame0)
    final = telescope(instance, [(1800, 1)], arithmetic)
    return gens([*fields, *idx, *params], intros(hs, final))


if __name__ == '__main__':
    certify(prove)
