"""Substitute the eight-digit design in the discrepancy lemma and reindex the tests."""
from designed import *


def estimate(fam, phys, facts, pq, p, d):
    q = suc(p)
    r = span.up(q, 5)
    n, _, _, e, limit, c, *roots = vs(2102, 9)
    h = AV.hardbit(fam.f)
    assert not W.masks[abs(h)] & (W.masks[M.I] | W.masks[M.J])
    test = insertion()

    def insert(a, b):
        if b == W.Z:
            try:
                tag, xs = parts(a)
            except (ValueError, AssertionError, IndexError):
                return R(a, b)
            if tag == 62:
                return test(a, b)
            if tag == 57:
                return W.sub(W.sub(h, V(3119), xs[0]), V(3935), xs[1])
        return R(a, b)
    rename = {1800: 3826, 3942: 3827, 1762: 3828}
    src = expand.copy('permuted', insert, lambda i: rename.get(i, i))
    hs, out = guards_of(at(src, *phys, q, r, n, M.A, d, e, limit, c, *roots))
    assert len(hs) == 32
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
            17: both, 18: size(mul(q, W.O)), 19: size(mul(r, mul(q, W.O))), 20: pr, 21: at(D.zgt, p), 31: fam, 24: size(mul(r, W.O))}
    for j in (27, 28, 29, 30):
        bound = W.expr[hs[j]][1]

        def pay(t):
            if t == c:
                return credit
            if (W.masks[t] & W.masks[c]) == 0:
                return pa(15, t)
            _, l, r0 = W.expr[t]
            return prod_bound(pay(l), pay(r0))
        ok = pay(bound)
        proofs[j] = le_lt(ok, size(D.data(ok)[0]))
    for idx, proof in proofs.items():
        assert proof.f == hs[idx], (idx, show(proof.f, 5), show(hs[idx], 5))
        out = cut(proof, out)
    remaining = [f for j, f in enumerate(hs) if j not in proofs]
    return gens([n, e, limit, c, *roots], intros([credit.f, *remaining], out))


def build_revised():
    params, hard = constants()
    A, h, ht, b, u, pre, c, m, l, p, d = params
    q = suc(p)
    layout, args = parameters()
    fixed = expand.copy('fixed', insertion())
    guards, discrepancy = guards_of(at(fixed, *params))
    assert len(guards) == 22
    C.m = span.up(q, 6)
    pos = proj(hyp(guards[7]), 0)
    phys, facts, side = space(ht, q, [b, u, pre])
    assert guards[9:15] == side
    est = estimate(discrepancy, phys, facts, pos, p, d)
    inner = gens(params, intro(conj(*guards), apply(intros(guards, est), *split(hyp(conj(*guards)), 22))))
    return gens([*layout, *args], at(inner, *args))


if __name__ == '__main__':
    M.init(sys.argv[1])
    W.finish(build_revised())
