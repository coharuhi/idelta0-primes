"""Insert the common hard-bit function in the masked tree argument."""
from selected import *
import mixed as M, heightcost as H0


def hardbit(f):
    def first(g):
        return -W.expr[-g][1]

    def enter(g):
        return W.expr[-W.expr[-g][2]][2]

    def weighted(s):
        assert W.expr[s][0] == 'S'
        return enter(W.expr[first(W.expr[s][-1])][2])
    upper = first(enter(enter(f)))
    outer = -W.expr[enter(upper)][1]
    inner = -W.expr[weighted(outer)][1]
    clamp = -W.expr[weighted(inner)][1]
    test = -W.expr[first(clamp)][1]
    return -first(W.expr[test][1])


def estimate(fam, phys, facts, pq, p, d):
    q = suc(p)
    r = span.up(q, 5)
    n, _, _, e, limit, c, *roots = vs(2102, 9)
    h = hardbit(fam.f)
    assert not W.masks[abs(h)] & (W.masks[M.I] | W.masks[M.J])

    def insert(a, b):
        if b == W.Z:
            try:
                tag, xs = parts(a)
            except (ValueError, AssertionError, IndexError):
                return R(a, b)
            if tag == 57:
                return W.sub(W.sub(h, V(3119), xs[0]), V(3935), xs[1])
        return R(a, b)
    rename = {1800: 3826, 3942: 3827, 1762: 3828}
    src = expand.copy('partial', insert, lambda i: rename.get(i, i))
    hs, out = guards_of(at(src, *phys, q, r, n, M.A, d, e, limit, c, *roots))
    assert len(hs) == 27
    cmp = bounds(q, p, pq)

    def size(z):
        return le_lt(cmp(z, span.up(q, 8)), at(D.gt, span.up(q, 8)))
    credit = hyp(LE(c, span.up(q, 7)))
    top = span.up(q, 7)

    def lift_cap(u):
        return prod_bound(pa(15, u), credit)
    left = le_lt(lift_cap(q), size(mul(q, top)))
    both = le_lt(prod_bound(pa(15, r), lift_cap(q)), size(mul(r, mul(q, top))))
    pr = at(D.zgt, p)
    for _ in range(5):
        pr = span.pos2(pr)
    proofs = {**dict(enumerate(facts)), 4: size(W.O), 14: cmp(q, phys[2]), 15: left, 16: cmp(r, phys[2]),
            17: both, 18: size(mul(q, W.O)), 19: size(mul(r, mul(q, W.O))), 20: pr, 21: at(D.zgt, p), 26: fam}
    for idx, proof in proofs.items():
        assert proof.f == hs[idx], (idx, show(proof.f, 5), show(hs[idx], 5))
        out = cut(proof, out)
    remaining = [f for j, f in enumerate(hs) if j not in proofs]
    return gens([n, e, limit, c, *roots], intros([credit.f, *remaining], out))


def build():
    A = M.A
    h = V(1800)
    frame = vs(1200, 5)
    ht, b, u, m, c = frame
    p = V(1762)
    q = suc(p)
    d = V(3942)
    x = twice(h)
    C.m = span.up(q, 6)
    src = reuse.copy('hybrid')

    def enter(pr, f):
        t = W.expr[pr.f][1]

        def inside(g):
            out = f(g)
            return choose(E(t, out.f), t, out)
        return unpack(pr, t, inside)

    def bounded(pr, f):
        return enter(pr, lambda z: pair(proj(z, 0), f(proj(z, 1))))

    def fill(g):
        info, rest = split(g)
        *frm, credit, limit = split(info, 9)

        def field(summary):
            *assumptions, rule = split(summary, 9)
            small, _, hi = assumptions[:3]
            lower = hyp(LT(W.Z, d))
            upper = hyp(LE(d, span.up(x, 8)))
            fam = apply(at(rule, d), lower, upper)
            # Use the first conjunct of the field laws for 1 < q.
            pos = proj(assumptions[5], 0)
            bound = pa(15, x)
            nine = W.O
            for _ in range(8):
                nine = suc(nine)
            for _ in range(12):
                bound = le_le(bound, D.factor(at(D.zgt, W.expr[nine][1]), D.data(bound)[0]))
            assert D.data(bound)[0] == D.data(credit)[1], (show(D.data(bound)[0], 7), show(D.data(credit)[1], 7))
            value = le_le(hi, H0.lift_power(le_le(bound, credit), 11))
            phys, facts, side = space(ht, q, [b, u, m])
            out = estimate(fam, phys, facts, pos, p, d)
            extras = frm[:4] + [frm[6], value]
            for a, l in zip(extras, side):
                assert a.f == l
                out = cut(a, out)
            return pack(*assumptions, gen(d, intros([lower.f, upper.f], out)))

        def address(g):
            *layout, choice = split(g, 6)
            return pack(*layout, bounded(choice, field))
        return pair(info, bounded(rest, lambda g: bounded(g, address)))

    def within(g, k=5):
        if not k:
            return fill(g)
        return enter(g, lambda z: within(z, k - 1))

    def sized(g):
        fit, maximal, storage = split(g, 3)
        return pack(fit, maximal, within(storage))
    return gen(A, bounded(at(src, A), sized))


if __name__ == '__main__':
    M.init(sys.argv[1])
    W.finish(build())
