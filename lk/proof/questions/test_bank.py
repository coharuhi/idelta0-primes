"""One definition for every period, kind of test, two list indices and cut value."""
from question_site import *
from site_capacity import size_parameters, request_size


def transfer_indicator(p, comparison):
    forward, back = split(comparison)
    pos, neg = split(p)
    raw = -W.expr[forward.f][1]
    direct = W.expr[forward.f][2]
    first = use(pos, use(back, hyp(direct)))
    second = use(neg, contrapose(use(forward, hyp(raw)), raw))
    return pair(intro(direct, first), intro(-direct, second))


def contexts(q):
    K = rep(q, 16)
    return [*ran(vv(921, 4), K), (V(925), rep(K, 2))]


def specialize(bank, relation, q, n, M, loc, pos, room):
    K = rep(q, 16)
    D0 = rep(q, 7)
    idx = contexts(q)
    *digits, t = [x for x, b in idx]
    short, decode = split(many(law(relation, K, pos), *slots0(idx[:-1])))
    id0 = code(K, digits)
    item = law(bank, id0, lt_trans(short, room), t, lt_trans(hyp(LT(*idx[-1])), room))
    T = tree_graph(item, n, M)
    *all0, leaf = split(item, 5)
    y, v = V(2392), V(2396)
    small = [(y, M), (v, suc(D0))]
    node = T(W.Z, y, v)
    value = apply(many(leaf, *slots0(small)), hyp(node))
    actual = transfer_indicator(value, at(decode, t, y))
    new = intro_all(small, intro(node, actual))
    result = pack(*all0, new)
    distinguish(result.f, smalltree(n, M, D0, twice(W.O), loc, T, lambda y: question(digits, t, y)))
    return intro_all(idx, result)


def prove(site_proof, capacity, storage, digits):
    setup_arrays()
    fields, idx, params, _ = coordinates()
    h, b, m, J, Q, Y, j = fields
    n = row(idx[-1])
    M, w, loc, test = image_test(fields, idx, params)
    q = radix(up(h))
    hs = site_assumptions(fields, idx)
    *given, end, each, same, diff, full = map(hyp, hs)
    pq = proj(given[9], 0)
    pos = lt_le(pq, grow_le(pq, 16))
    cover, limit, *laws = split(full, 6)
    instance = at(site_proof, *fields, *idx, request_size(h, b))

    def arithmetic(p):
        _, maximal, rest = split(p, 3)

        def frame0(data):
            info, next0 = split(data)
            initial = split(info, 9)[:4]

            def placed(status):
                cert, _, _, ready = split(status, 4)
                data = split(cert, 17)
                extra = [maximal, *initial, *data[:11], data[13], proj(data[14], 0)]
                fit = law(capacity, *fields, *idx, *size_parameters(), *given, end, *laws, *extra)
                pn, reach, _, price, _ = split(fit, 5)
                volume = law(storage, h, b, *size_parameters(), given[0], *extra)
                legal = law(ready, n, pn, reach)

                def choose0(tree):
                    selected = law(tree, M, rep(q, 7), price, proj(end, 0), each, same, diff, cover)
                    key = V(2904)

                    def close(lc, both):
                        result = specialize(both, digits, q, n, M, loc, pos, volume)
                        return choose(E(key, result.f), key, result)
                    return get(selected, key, close)
                return telescope(legal, [(2412, 1), (2413, 6), *stages2()], choose0)
            return telescope(next0, stages1(), placed)
        return telescope(rest, stages0(), frame0)
    final = telescope(instance, [(1800, 1)], arithmetic)
    return gens([*fields, *idx], intros(hs, final))


if __name__ == '__main__':
    certify(prove)
