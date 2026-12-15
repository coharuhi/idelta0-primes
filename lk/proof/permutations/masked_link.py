"""Supply the two indices at each seed using the actual diagonal bit at every query."""
from designed import *
import bitappend as BA
from advance import or1, or2


def before(f):
    return -W.expr[f][1]


def after(f):
    return W.expr[f][2]


def shift(f, x, i):
    v = V(191)
    assert not W.masks[abs(f)] & W.masks[v]
    return W.sub(f, x, i)


def unpack_hard(base):
    f = body(base)
    for _ in range(2):
        f = rest(W.expr[f][2])
    perm1, perm2 = first(f), first(rest(f))
    f = body(body(body(body(rest(rest(f))))))
    law1, law2 = before(f), before(after(f))
    f = after(after(f))
    gates = []
    for _ in range(6):
        f = body(f)
        gates.append(before(f))
        f = after(f)
    selector = before(first(gates[1]))
    return -first(W.expr[selector][1]), gates, f, perm1, perm2, law1, law2


def binary(flag, v, c):
    return AND(IF(flag, EQ(v, c)), IF(-flag, EQ(v, W.Z)))


def route(h, a, b, packed, agree):
    prior = OR(AND(-h, a), AND(h, b))
    latter = OR(AND(-packed, a), AND(packed, b))

    def move(f, g, equiv):
        l, r = split(equiv)
        x, y = W.expr[f][1:]
        l0 = prove_by_contra(first(W.expr[g][1]) * -1, use(r, hyp(-first(W.expr[g][1]))), proj(hyp(x), 0))
        left = or1(pair(l0, proj(hyp(x), 1)), W.expr[g][2])
        right = or2(W.expr[g][1], pair(use(l, proj(hyp(y), 0)), proj(hyp(y), 1)))
        return cases(hyp(f), left, right)
    return BA.equiv(prior, latter, move(prior, latter, agree), move(latter, prior, BA.reflect(agree)))


def generate_link(included=False):
    layout, p = get_layout()
    params = list(vs(172, 9)) + [p, V(181)]
    layout[-1] = params[0]
    q = suc(p)
    r = span.up(q, 5)
    pq = at(D.zgt, p)
    N = layout[10]
    u = layout[13]
    row = layout[18]
    n, e, limit, c, *roots = times = [V(2102), *vs(2105, 6)]
    z, X, T, x, t = map(V, [2112, 2114, 2115, 2120, 2121])
    a, d = vs(182, 2)
    extra = vs(2816, 5)
    top = suc(span.up(q, 8))
    src = (reuse.copy if included else supply.hold)('revised')
    whole = at(src, *parameters()[0], *params)
    required, usable = guards_of(whole)
    hs, out = guards_of(at(usable, *times))
    assert len(required) == 1 and len(hs) == 14
    target = hs[11]
    h, gates, result, perm1, perm2, law1, law2 = unpack_hard(target)

    def hard(k, v):
        return W.sub(W.sub(h, x, k), t, v)

    def packbit(y):
        return Bex(a, r, Bex(d, q, AND(EQ(y, PP.write_pair(q, d, a)), hard(a, d))))
    seed = V(184)

    def mapper(left, right):
        if right == W.Z:
            try:
                op, args = parts(left)
            except (ValueError, AssertionError, IndexError):
                return R(left, right)
            if op == 6 and len(args) == 1:
                return packbit(args[0])
            if op == 5 and len(args) == 2:
                return tagged(5, seed, *args)
        return R(left, right)
    raw = at(gen(seed, expand.copy('indices', mapper)), z)
    guards, table = guards_of(at(raw, *layout))
    assert len(guards) == 26
    lx, lt = hyp(LT(x, r)), hyp(LT(t, q))
    point = PP.write_pair(q, t, x)
    low = D.H(pa(12, q, r), M.F.pair_lt(pq, lt, lx))
    include = intro_exists(packbit(point), [(x, lx), (t, lt)], pair(refl(point), hyp(h)))

    def unpacked(la, ld, data):
        law, yes = split(data)
        v = PP.Parts(point, q, pq, (t, x), (lt, lx), refl(point))
        w = PP.Parts(point, q, pq, (d, a), (ld, la), law)
        lo, hi = w.same(v)
        return rw(lo, lambda s: hard(x, s), rw(hi, lambda s: hard(s, d), yes))
    reverse = wrap_ex(hyp(packbit(point)), [a, d], unpacked)
    change = BA.equiv(h, packbit(point), include, reverse)
    # Inspect the formulas under the two existential bounds to write
    # a leaf hypothesis without test indices.
    f = table.f
    for _ in extra:
        f = body(f)
    for _ in range(2):
        f = rest(W.expr[f][2])
    laws = split(hyp(W.sub(body(f), V(2810), point)), 3)
    leaf = [after(first(p.f)) for p in laws]
    assert all(not W.masks[abs(v)] & (W.masks[M.I] | W.masks[M.J]) for v in leaf)
    values = vs(2600, 6)
    formula = conj(*(Ball(v, top, IF(g, binary(b, v, c))) for v, g, b in zip(values[::2], gates[::2], leaf)))
    pos1, pos2 = hyp(LT(X, r)), hyp(LT(T, q))
    local = Ball(X, r, Ball(T, q, Ball(x, r, Ball(t, q, chain(law1, law2, formula)))))
    req = Ball(z, limit, conj(perm1, perm2, PP.exists_([(name, u) for name in extra], local)))
    lz = hyp(LT(z, limit))
    px, pt, provided = split(inst(hyp(req), z, lz), 3)

    def given(*stuff):
        *bounds, law = stuff
        indexed = many(table, *zip(extra, bounds))

        def execute(li, lj, record):
            actual = split(inst(record, point, low), 3)
            assert all(p0.f == p1.f for p0, p1 in zip(laws, actual))
            a0, a1 = [before(first(g)) for g in gates[3::2]]
            actual = [BA.combine_iff(route(h, a0, a1, packbit(point), change), actual[0]), *actual[1:]]
            prescribed = split(apply(many(law, (X, pos1), (T, pos2), (x, lx), (t, lt)), hyp(law1), hyp(law2)), 3)
            ls = [hyp(LT(v, top)) for v in values]
            reads = list(map(hyp, gates))

            def evaluate(i):
                v, w = values[2 * i:2 * i + 2]
                gs, code = reads[2 * i:2 * i + 2]
                encoding = use(inst(prescribed[i], v, ls[2 * i]), gs)
                assert first(code.f) == IF(before(first(actual[i].f)), EQ(w, W.O))

                def yes(test):
                    truth = use(proj(actual[i], 0), test)
                    eq = use(proj(encoding, 0), truth)
                    eq2 = use(proj(code, 0), test)
                    return combine(eq, flip(pa(10, c)), lift(flip(eq2), lambda s: mul(c, s)))

                def no(test):
                    false = prove_by_contra(leaf[i], use(proj(actual[i], 1), hyp(leaf[i])), test)
                    eq = use(proj(encoding, 1), false)
                    eq2 = use(proj(code, 1), test)
                    return combine(eq, flip(pa(9, c)), lift(flip(eq2), lambda s: mul(c, s)))
                return by_cases(before(first(code.f)), yes, no)
            proof = pack(*(evaluate(i) for i in range(3)))
            assert proof.f == result
            for v, g in reversed(list(zip(values, gates))):
                proof = intro_all([(v, top)], intro(g, proof))
            bridge = pack(px, pt, intro_all([(X, r), (T, q), (x, r), (t, q)], intros([law1, law2], proof)))
            return intro_exists(body(target), [(M.I, li), (M.J, lj)], bridge)
        return wrap_ex(indexed, [M.I, M.J], execute)
    supplied = intro_all([(z, limit)], wrap_ex(provided, extra, given))
    assert supplied.f == target
    result0 = cut(supplied, out)
    summary = gens(times, intros([*hs[:11], req, *hs[12:]], result0))
    done = gens([*parameters()[0], *params, row], intros([*required, *guards], summary))
    return done if included else intro(src.f, done)


if __name__ == '__main__':
    M.init(sys.argv[1])
    pr = generate_link('--include' in sys.argv)
    if '--include' not in sys.argv:
        v = V(149)
        pr = gen(v, intro(before(pr.f), at(use(pr, hyp(before(pr.f))), v)))
    W.finish(pr)
