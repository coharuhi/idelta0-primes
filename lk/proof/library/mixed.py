"""One common hard predicate fools every pair in the test family."""
from selected import *
import product as PP, parity as Y, family as F


def init(path):
    global A, I, J, two
    C.init0(path, 5)
    smooth.Z, smooth.O = W.Z, W.O
    smooth.a, smooth.c, smooth.k = vs(240, 3)
    ranks.Z, ranks.O = W.Z, W.O
    I, J, A = vs(3805, 3)
    two = twice(W.O)


def guess(idx, x, t):
    a, b = vs(3808, 2)
    return Bex(a, A, Bex(b, two, AND(EQ(idx, PP.write_pair(two, b, a)), Y.iff(EQ(b, W.Z), tagged(62, a, x, t)))))


def tests(a, b):
    if b == W.O:
        try:
            key, xs = parts(a)
        except (ValueError, AssertionError, IndexError):
            return R(a, b)
        if key == 35 and len(xs) == 3:
            return guess(*xs)
    return R(a, b)


def compare(bit, e):
    return PP.write_pair(two, bit, e)


def charged(fam, bit, e, r, q):
    p = twice_pos(pa(6))
    lb = at(D.gt, W.O) if bit == W.O else p
    le = hyp(LT(e, A))
    pos = compare(bit, e)
    charge = inst(fam, pos, F.pair_lt(p, lb, le))
    x, t = vs(1853, 2)
    u, v = vs(3810, 2)
    g = guess(pos, x, t)
    test = tagged(62, e, x, t)
    flag = EQ(bit, W.Z)
    raw = Y.iff(flag, test)

    def analyze(lu, lv, pr):
        eq0, output = split(pr)
        left = PP.Parts(pos, two, p, (bit, e), (lb, le), refl(pos))
        right = PP.Parts(pos, two, p, (v, u), (lv, lu), eq0)
        low, hi = left.same(right)
        fixed = rw(flip(hi), lambda z: Y.iff(EQ(v, W.Z), tagged(62, z, x, t)), output)
        return rw(flip(low), lambda z: Y.iff(EQ(z, W.Z), test), fixed)
    forward = intro(g, wrap_ex(hyp(g), [u, v], analyze))
    back = intro(raw, intro_exists(g, [(e, le), (bit, lb)], pair(refl(pos), hyp(raw))))
    fst, snd = split(hyp(raw))
    if bit == W.Z:
        h = refl(W.Z)
        yes = use(fst, h)
        no = pair(intro(flag, hyp(test)), intro(test, h))
        no = weak(no, {test})
    else:
        neq = prove_by_contra(flag, H(hyp(flag), pa(6)), pa(15, W.Z))
        yes = prove_by_contra(test, use(snd, hyp(test)), neq)
        no = pair(intro(flag, absurd(hyp(flag), neq, test)), intro(test, absurd(hyp(test), hyp(-test), flag)))
    mirror = Y.compose(pair(forward, back), pair(intro(raw, yes), intro(yes.f, no)))
    return intro_all([(x, r), (t, q)], mirror), charge


def hardbit(f):
    def lhs(g):
        return -W.expr[-g][1]

    def rhs(g):
        return W.expr[g][2]
    # The score is a double sum of twice the agreement indicator.
    # Parse only its outer connectives. The entire result is compared
    # syntactically to the score already obtained from the proof.
    def weight(s):
        assert W.expr[s][0] == 'S'
        return rhs(-rhs(-rhs(lhs(W.expr[s][-1]))))
    mass = lhs(-rhs(-rhs(f)))
    score = weight(lhs(-weight(mass)))
    return rhs(lhs(lhs(-lhs(lhs(-score)))))


def mixing(fam, phys, facts, pq, n, d):
    q = suc(n)
    r = span.up(q, 5)
    m = phys[2]
    choices = [(W.O, I), (W.Z, J), (W.Z, I), (W.O, J)]
    codes = [compare(*c) for c in choices]
    mirrors, claims = zip(*(charged(fam, *c, r, q) for c in choices))
    h = hardbit(claims[0].f)
    assert all(hardbit(c.f) == h for c in claims)

    def insert(a, b):
        if b != W.Z:
            return R(a, b)
        try:
            key, xs = parts(a)
        except (ValueError, AssertionError, IndexError):
            return R(a, b)
        if key == 55:
            return tagged(62, I, *xs)
        if key == 56:
            return tagged(62, J, *xs)
        if key == 57:
            return W.sub(W.sub(h, V(3119), xs[0]), V(3935), xs[1])
        if 58 <= key <= 61:
            return guess(codes[key - 58], *xs)
        return R(a, b)
    f = at(expand.copy('fourguesses', insert, lambda i: {1800: 3826, 3942: 3827}.get(i, i)), *phys, q, r, d)
    hs, out = guards_of(f)
    cmp = bounds(q, n, pq)

    def size(z):
        return le_lt(cmp(z, span.up(q, 8)), at(D.gt, span.up(q, 8)))
    proofs = [*facts, size(W.O), cmp(q, m), size(mul(q, W.O)), size(mul(q, two)),
        cmp(r, m), size(mul(r, mul(q, W.O))), size(mul(r, mul(q, two))), *mirrors, *claims]
    assert len(proofs) == len(hs)
    for i, (g, p) in enumerate(zip(hs, proofs)):
        assert p.f == g, (i, show(g, 6), show(p.f, 6))
        out = cut(p, out)
    return intro_all([(I, A), (J, A)], out)


def build():
    params = list(map(V, [3893, 3894, 3895, 3896, 400, 3897, 3898, 3899, 3900, 3901, 3902, 3903, 464, 3904]))
    h, b, u, m, n, _, d = params[5:12]
    q = suc(n)
    C.m = span.up(q, 6)
    phys, facts, side = space(h, q, [b, u, m])
    hs, fam = guards_of(at(expand.copy('family', tests), *params, mul(two, A)))
    assert hs[9:15] == side
    out = mixing(fam, phys, facts, proj(hyp(hs[7]), 0), n, d)
    return gens([*params, A], intros(hs, out))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(build())
