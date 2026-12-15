"""One fixed missed message defeats a whole indexed predictor family.
All description reads are specialized to bit-by-bit decoding tests."""
from advice import *
import beyond as U, missed as M, routing as T
from functools import cache
sys.setrecursionlimit(100000)


def alias(t):
    for x, v in mapping.items():
        t = W.sub(t, x, v)
    return t


def ask(a, i):
    key, xs = parts(a)
    assert key == 35 and len(xs) == 2
    return R(address(35, [i, *xs]), W.O)


@cache
def indexed(f, i):
    if f < 0:
        return -indexed(-f, i)
    op, *args = W.expr[f]
    if op == 'R' and args[1] == W.O:
        return ask(args[0], i)
    if op == 'v':
        return f
    return W.syntax(op, *(indexed(t, i) for t in args))


def num(c, z, w, i):
    return PP.write_pair(n, c, PP.write_pair(m, z, PP.write_pair(sq, w, i)))


def slot(k, u, c, z, w, i):
    out = content
    for v, a in zip((U.k, U.u, U.c, U.z, U.label, row), (k, u, c, z, w, i)):
        out = W.sub(out, v, a)
    return out


def table(p, k, u):
    relation = AND(EQ(p, num(*digits)), slot(k, u, *digits))
    return PP.exists_(axes, relation)


def substitute(a, b):
    if W.expr[a][0] == '+':
        _, f, p = W.expr[a]
        if W.expr[f][0] == '*' and W.expr[f][2] == M.B:
            return table(p, W.expr[f][1], b)
    if b == W.O:
        try:
            key, xs = parts(a)
        except (ValueError, AssertionError, IndexError):
            return R(a, b)
        return ask(a, idx) if key == 35 else R(a, b)
    return R(a, b)


def init_family(path):
    global idx, A, row, content, mapping, n, q, sq, m, limit, axes, digits, params, adv
    U.setup0(path)
    idx, A, row = vs(3890, 3)
    old = M.pars + U.params
    mapping = dict(zip([x for x in old if x not in [M.B, G.poly]], vs(3893, 12)))
    assert len(mapping) == 12
    params = list(map(alias, old))
    n, q, m = map(alias, (T.n, T.q, C.m))
    sq = suc(q)
    limit = hyp(LE(mul(n, mul(m, mul(sq, A))), M.B))
    digits = [U.c, U.z, U.label, row]
    axes = list(zip(digits, [n, m, sq, A]))
    content = indexed(alias(U.allbits(U.k, U.u)), row)
    assert not W.masks[abs(content)] & sum(W.masks[i] for i in mapping)


def pair_lt(pos, low, hi):
    base = D.data(pos)[1]
    b, size = D.data(hi)
    return lt_le(H(flip(D.succmul(base, b)), D.add_l(mul(base, b), low)),
                 D.times_l(pos, D.discard(b, size, hi)))


def make_facts(laws):
    global pos
    s0 = flip(trans(pa(3, W.Z, W.O), pa(1, W.O)))
    pn = use(at(D.pred, W.Z, n), L(s0, proj(laws, 0)))
    # q and m are actual successor and iterated-square terms.
    pm = at(D.zgt, n)
    for _ in range(6):
        pm = PP.product_pos(pm)
    assert D.data(pm)[1] == m
    pos = [pn, pm, at(D.zgt, q)]


def code(bound):
    u = bound[-1]
    for base, v in reversed(list(zip(pos, bound))):
        u = pair_lt(base, v, u)
    return lt_le(u, limit)


def compare(values, bounds, others, limits, e):
    # Repeated uniqueness of division. The two high quotients have
    # no extra upper bound in this lemma.
    a, b = values, others

    def tails(xs):
        t = [xs[-1]]
        for k, r in reversed(list(zip(pos, xs))):
            t.insert(0, PP.write_pair(D.data(k)[1], r, t[0]))
        return t
    src, dst = tails(a), tails(b)
    result = []
    for j, f in enumerate(pos):
        base = D.data(f)[1]
        l = PP.Parts(src[j], base, f, (a[j], src[j + 1]), (bounds[j], None), refl(src[j]))
        r = PP.Parts(src[j], base, f, (b[j], dst[j + 1]), (limits[j], None), e)
        low, e = l.same(r)
        result.append(low)
    return result + [e]


def matches(values, bounds):
    p = num(*values)
    k, u = U.k, U.u
    f = table(p, k, u)
    goal = slot(k, u, *values)
    unknown = vs(3885, 4)

    def inspect(*data):
        e, entry = split(data[-1])
        eqs = compare(values, bounds, unknown, data[:-1], e)
        for j, h in enumerate(eqs):
            entry = rw(flip(h), lambda x: slot(k, u, *values[:j], x, *unknown[j + 1:]), entry)
        return entry
    yes = intro(f, wrap_ex(hyp(f), unknown, inspect))
    no = intro(goal, intro_exists(f, list(zip(values, bounds)), pair(refl(p), hyp(goal))))
    accepts = intro_all([(u, M.B)], pair(yes, no))
    return intro_all([(k, suc(alias(M.L0)))], intro(smooth.dy(k), accepts))


def hardness(pr, adv):
    li = hyp(LT(idx, A))
    names = vs(3842, 3)

    def inspect(lc, lz, lw, miss):
        values = [*names, idx]
        bounds = [lc, lz, lw, li]
        p = num(*values)
        lp = code(bounds)
        must_fail = inst(miss, p, lp)
        works = matches(values, bounds)
        assert must_fail.f == -works.f, (show(must_fail.f, 10), show(works.f, 10))
        return absurd(works, must_fail, LT(idx, idx))
    bad = wrap_ex(pr, names, inspect)
    return intro_all([(idx, A)], prove_by_contra(adv, bad, pa(15, idx)))


def build():
    source = expand.copy('beyond', substitute)
    print('table instance emitted', W.total_lines, flush=True)
    hs, out = guards_of(at(source, *params))
    assert len(hs) == 22
    make_facts(hyp(hs[7]))
    pr = hardness(out, hs[-1])
    return gens([*params, A], intros([*hs[:-1], limit.f], pr))


if __name__ == '__main__':
    init_family(sys.argv[1])
    W.finish(build())
