"""Express the integer lazy recurrence in the 34 unsigned leaf slots of S213."""
from mean_premises import *
from path_endpoints import value_index


def mean_identity(terms, values, eqs, rule, D0):
    # Every occurrence is an ordinary substitution justified by equality.
    prescribed = dict(zip(values, [D.data(e)[1] for e in eqs]))
    f = terms
    for v, new in prescribed.items():
        f = W.sub(f, v, new)
    left0, right0 = W.expr[f][1:]
    a, b = D.data(rule)
    norm = setup_normal()[0]
    offset = mul(num(8), mul(D0, W.expr[W.expr[b][1]][2]))
    change = lift(rule, lambda u: add(mul(D0, u), offset))
    first, last = D.data(change)
    proof = combine(norm(left0, first), change, norm(last, right0))
    targets = [terms]
    for v, new in prescribed.items():
        targets.append(W.sub(targets[-1], v, new))
    for j in reversed(range(len(values))):
        proof = cut(flip(eqs[j]), cut(proof, W.subst_lemma(values[j], targets[j], prescribed[values[j]], values[j])))
    return proof


def prove(instance, paths):
    setup_arrays()
    x, u, c, e, r, t, D0, f, eps = vs = mean_parameters()
    n = row(x)
    hs = lazy_hs(*vs)
    facts = list(map(hyp, hs))
    all_paths = split(law(paths, *frame(), x, u, c, e, r, D0, f, *facts[:24]), 8)
    base = mean_at(instance, x, u, c, e, D0)
    target = premise_list(base)[0][-1]
    y = V(3303)
    ly = hyp(LT(y, u))
    values = vv(1480, 34)
    limits = ran(values, suc(mul(c, D0)))
    terms, identity = body(target, [(y, u), *limits], 34)
    ls = [p for val, p in slots0(limits)]
    given = list(map(hyp, terms))
    local = hyp(local_witness(x, u, c, r, t, eps))
    neighbors = vv(2614, 8)
    inputs = vv(1570, 10)
    v = aux_vars()

    def take(*ar):
        *bounds, record = ar
        data = split(record, 22)
        positions = [(y, ly), *zip(neighbors, bounds[:8])]
        reads = list(zip(inputs, bounds[8:18]))

        def entry_value(after):
            num0 = 1 - int(after)
            val, lval = reads[int(after)]
            unique = facts[26 if after else 5]
            h = V(1681)

            def compare(lh, reading):
                entry0, fixed = split(reading)
                same = law(unique, W.Z, at(D.zgt, n), y, ly, h, lh, val, lval, entry0, data[int(after)])
                return combine(fixed, pa(1, mul(D0, h)), lift(same, lambda j: mul(D0, j)))
            return get(given[num0], h, compare)
        equalities = [entry_value(True), entry_value(False)]
        for i, path in enumerate(all_paths):
            fixed, steps = split(path)
            L = path_length(x, i)
            target0 = value_index(i)
            for forward in (0, 1):
                j, lj = (L, at(D.gt, L)) if forward else (W.Z, at(D.zgt, L))
                k = target0 if forward else 0
                offset = 2 + 4 * i + 2 * forward
                arg = 0 if k == 0 else k + 1
                gate = data[9 + k] if k else at(fixed, y)
                if i >= 4 and forward:
                    expected = path_vertex(x, u, i, W.O, y, positions[k][0])
                    gate = or2(W.expr[expected][1], pair(refl(W.O), gate))
                exact = split(inst(steps, j, lj), 4)[3]
                result = law(exact, y, ly, *positions[k], *reads[arg], values[offset], ls[offset], gate, data[arg], given[offset])
                equalities.extend([result, given[offset + 1]])
        return mean_identity(identity, values, equalities, data[-1], D0)
    result = wrap_ex(inst(local, y, ly), [*neighbors, *inputs, *v], take)
    leaf = intro_all([(y, u), *limits], intros(terms, result))
    distinguish(leaf.f, target)
    return gens([*frame(), *vs], intros([*hs, local.f], leaf))


if __name__ == '__main__':
    certify(prove)
