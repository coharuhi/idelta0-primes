"""One projection block is read by one deterministic probe. Only the previous small state is needed."""
from adaptive_tape import *


def residue(M, z, v):
    d = V(2760)
    return Bex(d, suc(z), EQ(z, ap(M, d, v)))


def readout(K, J, j, h, s, seed):
    return AND(IF(EQ(j, J), seed(s)), IF(LT(j, J), residue(K, h, s)))


def local_rule(K, J, j, h, x, l, w, seed, step):
    s = V(2761)
    return Bex(s, K, AND(readout(K, J, suc(j), h, s, lambda t: seed(x, t)), step(l, s, w)))


def probe(a, x, s):
    return literal(214, [a, x], s)


def transition(a, l, u, s):
    return literal(215, [a, l, u], s)


def laws1(K, N, see=probe, advance=transition):
    a, x, u, v, t, l = vv(2762, 6)
    return [every([(a, K), (x, N), (u, K), (v, K)], [see(a, x, u), see(a, x, v)], EQ(u, v)),
       every([(a, K), (l, K), (t, K), (u, K), (v, K)], [advance(a, l, t, u), advance(a, l, t, v)], EQ(u, v))]


def same_remainder(K, pk, z, u, v, lu, lv, first, second):
    i, k = vv(2768, 2)
    return get(first, i, lambda _, f: get(second, k, lambda _, g: same(K, z, pk, u, i, lu, f, v, k, lv, g)[0]))


def last_digit(K, pk, h, w, lw):
    new = ap(K, h, w)
    small = le_le(D.factor(pk, h), D.in_sum(mul(K, h), w))
    return give(residue(K, new, w), h, D.bounded_succ(small), refl(new))


def prove():
    K, J, L, N, a, x, i, p, u, v, s, t = vv(2770, 12)
    j, h, l, w, z = vv(4065, 5)
    hs = [LT(W.Z, K), *laws1(K, N)]
    pk, seed, delta = map(hyp, hs)
    idx = [(a, K), (x, N)]
    la, lx = [v for _, v in slots0(idx)]

    def f(i, p, u):
        return readout(K, J, i, p, u, lambda y: probe(a, x, y))

    def rule(j, h, x, l, w):
        return local_rule(K, J, j, h, x, l, w, lambda x, u: probe(a, x, u), lambda l, t, u: transition(a, l, t, u))
    args = [(i, suc(J)), (p, L), (u, K), (v, K)]
    li, lp, lu, lv = [v for _, v in slots0(args)]
    first, second = hyp(f(i, p, u)), hyp(f(i, p, v))

    def initial(e):
        return apply(many(seed, *slots0(idx), (u, lu), (v, lv)), use(proj(first, 0), e), use(proj(second, 0), e))

    def later(lt):
        return same_remainder(K, pk, p, u, v, lu, lv, use(proj(first, 1), lt), use(proj(second, 1), lt))
    single = intro_all(args, intros([first.f, second.f], with_le(D.from_succ(i, J, li), later, initial)))
    args = [(j, J), (h, L), (l, K), (w, K), (z, K)]
    lj, lh, ll, lw, lz = [v for _, v in slots0(args)]
    one, two = hyp(rule(j, h, x, l, w)), hyp(rule(j, h, x, l, z))

    def compare(ls, left, lt, right):
        prev, move = split(left)
        other, hit = split(right)
        same0 = apply(many(single, (suc(j), add_lt(lj, W.O)), (h, lh), (s, ls), (t, lt)), prev, other)
        next0 = rw(flip(same0), lambda r: transition(a, l, r, z), hit)
        return apply(many(delta, (a, la), (l, ll), (s, ls), (w, lw), (z, lz)), move, next0)
    equal = get(one, s, lambda *ar: get(two, t, lambda *bs: compare(*ar, *bs)))
    determ = intro_all(args, intros([one.f, two.f], equal))
    assert determ.f == determinate(K, J, L, x, rule)
    return gens([K, J, L, N], intros(hs, intro_all(idx, pair(single, determ))))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
