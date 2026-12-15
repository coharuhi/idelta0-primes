"""Fixed-slope permutations and an explicit short fiber code for affine labels modulo any positive integer."""
from pieces import *
from large_normal import setup_normal
import emit_lk


def init(path):
    sys.setrecursionlimit(30000)
    start(path)
    global Z, O, N, q, c, d, a, b, u, v, A0, B0, j, k, l, m, r, s, t, x, y, pos, derive
    Z, O = W.Z, W.O
    N, q, c, d, a, b, u, v, A0, B0, j, k, l, m, r, s, t, x, y = vv(200, 19)
    pos = hyp(LT(Z, N))
    _, _, derive = setup_normal()


def rem(z, u):
    p = V(220)
    return Bex(p, suc(z), EQ(z, add(mul(N, p), u)))


def value(c, a, b, u):
    return rem(add(a, mul(c, b)), u)


def code(c, d, b, u, v, j):
    return EQ(add(u, mul(d, b)), add(add(v, mul(c, b)), mul(N, j)))


def eq0(left0, right0, *eqs):
    return D.anti(derive(left0, right0, *[same_le(eq) for eq in eqs]), derive(right0, left0, *[same_le(flip(eq)) for eq in eqs]))


def reduce0(z, u, fn):
    def take(_, g):
        return get(g, u, lambda lu, eq: fn(lu, give(rem(z, u), m, _, eq)))
    return get(at(use(at(D.div, N), pos), z), m, take)


def residues():
    lx, ly = hyp(LT(x, N)), hyp(LT(y, N))
    left0, right0 = add(mul(N, k), x), add(mul(N, l), y)
    match = hyp(EQ(left0, right0))
    lo, hi = D.under(N, left0, pos, k, x, lx, refl(left0))
    small, large = D.under(N, left0, pos, l, y, ly, match)
    same = D.compare(pos, k, l, lo, hi, small, large)
    eq = cancel_left(rw(flip(same), lambda h: EQ(left0, add(mul(N, h), y)), match), x, y)
    return gens([x, y, k, l], intros([lx.f, ly.f, match.f], eq))


def permutation(uniq):
    # For every offset, the map a -> a+offset modulo N is a permutation.
    def shift(a, u):
        return rem(add(a, s), u)
    la, lu, lv, lb = [hyp(LT(i, N)) for i in [a, u, v, b]]
    total = intro_all([(a, N)], reduce0(add(a, s), u, lambda l, e: give(Bex(u, N, shift(a, u)), u, l, e)))
    h1 = hyp(shift(a, u))
    h2 = hyp(shift(a, v))

    def unique(_, h, __, g):
        return apply(at(uniq, u, v, k, l), lu, lv, trans(flip(h), g))
    one = intro_all([(a, N), (u, N), (v, N)], intros([h1.f, h2.f], get(h1, k, lambda *ar: get(h2, l, lambda *bs: unique(*ar, *bs)))))
    hb = hyp(shift(b, u))

    def identify(_, e, __, f):
        # a+s=Nk+u, b+s=Nl+u.
        eq = eq0(add(mul(N, l), a), add(mul(N, k), b), e, flip(f))
        return apply(at(uniq, a, b, l, k), la, lb, eq)
    inj = intro_all([(u, N), (a, N), (b, N)], intros([h1.f, hb.f], get(h1, k, lambda *ar: get(hb, l, lambda *bs: identify(*ar, *bs)))))

    def inverse(t0, gap):
        def take(la, raw):
            def check(lv, g):
                def witness(_, e, __, f):
                    # u+t=Nk+a, a+s=Nl+v, s+t=Ns.
                    eq = eq0(add(mul(N, s), u), add(mul(N, add(k, l)), v), e, f, flip(gap))
                    agree = apply(at(uniq, u, v, s, add(k, l)), lu, lv, eq)
                    actual = rw(flip(agree), lambda z: shift(a, z), g)
                    return give(Bex(a, N, shift(a, u)), a, la, actual)
                return get(raw, k, lambda *ar: get(g, l, lambda *bs: witness(*ar, *bs)))
            return get(inst(total, a, la), v, check)
        return reduce0(add(u, t0), a, take)
    onto = intro_all([(u, N)], smooth.gap_le(s, mul(N, s), t, D.factor(pos, s), inverse))
    return gen(s, pack(total, one, onto, inj))


def pairs():
    lc, ld, la, lb, lu, lv, lj, la0, lb0 = map(hyp, [LT(c, d), LT(d, q), LT(a, N), LT(b, N), LT(u, N), LT(v, N), LT(j, q), LT(A0, N), LT(B0, N)])
    src = hyp(value(c, a, b, u))
    dst = hyp(value(d, a, b, v))

    def find(_, p, __, w):
        left0 = add(a, mul(c, b))
        right0 = add(a, mul(d, b))
        lo, _ = D.under(N, left0, pos, k, u, lu, p)
        lo2, hi = D.under(N, right0, pos, l, v, lv, w)
        cmp = le_le(lo, D.plus_l(a, P.adjust(P.scale(b, weak_lt(lc)), mul(c, b), mul(d, b))))
        rev = hyp(LT(l, k))
        bad = lt_le(hi, le_le(D.times_l(pos, D.discard(l, k, rev)), cmp))
        order = prove_by_contra(rev.f, bad, pa(15, right0))
        small = lt_le(add_lt(la, mul(d, b)), D.plus_l(N, P.scale(d, weak_lt(lb))))
        upper = H(P.identity_eq(add(N, mul(d, N)), mul(N, suc(d))), small)
        less = le_lt(lo2, lt_le(upper, D.times_l(pos, D.discard(d, q, ld))))
        back = hyp(LE(q, l))
        fail = lt_le(less, D.times_l(pos, back))
        lt = prove_by_contra(back.f, fail, pa(15, mul(N, l)))

        def difference(i, eq):
            bounded = lt_le(lt, pa(15, q))
            li = le_lt(right(eq, right(pa(3, i, k), D.in_sum(i, k))), bounded)
            # d*b+u-v-c*b=N(l-k)
            mul0 = lift(eq, lambda z: mul(N, z))
            got = eq0(add(u, mul(d, b)), add(add(v, mul(c, b)), mul(N, i)), flip(p), w, flip(mul0))
            return give(Bex(j, q, code(c, d, b, u, v, j)), i, li, got)
        return smooth.gap_le(k, l, r, order, difference)
    exists = get(src, k, lambda *ar: get(dst, l, lambda *bs: find(*ar, *bs)))
    base = [(a, N), (b, N), (u, N), (v, N)]
    first = intro_all(base, intros([src.f, dst.f], exists))
    return first


def inject(perms):
    lc = hyp(LT(c, d))
    la, lb, la0, lb0, lu, lv, lj = map(hyp, [LT(z, w) for z, w in [(a, N), (b, N), (A0, N), (B0, N), (u, N), (v, N), (j, q)]])
    src = hyp(value(c, a, b, u))
    second = hyp(value(c, A0, B0, u))
    A = hyp(code(c, d, b, u, v, j))
    B = hyp(code(c, d, B0, u, v, j))

    def diff(_, eq):
        h = V(221)
        l = hyp(LE(h, Z))
        impossible = lt_le(lc, left(eq, right(pa(1, c), D.plus_l(c, l))))
        ph = prove_by_contra(l.f, impossible, pa(15, c))
        eb = lift(eq, lambda d: mul(d, b))
        eb0 = lift(eq, lambda d: mul(d, B0))
        raw = eq0(mul(h, b), mul(h, B0), eb, A, flip(B), flip(eb0))
        return D.anti(cancel_times(ph, same_le(raw)), cancel_times(ph, same_le(flip(raw))))
    h = V(221)
    goal = IF(LT(c, d), Bex(h, suc(d), EQ(add(c, h), d)))
    sameb = get(use(fact(goal, line('pa', 4, c, d, h)), lc), h, diff)
    valid = rw(flip(sameb), lambda t: value(c, A0, t, u), second)
    inj = split(at(perms, s), 4)[3]
    fresh = vv(230, 3)
    raw = intro_all([(v, N) for v in fresh], many(inj, *[(v, hyp(LT(v, N))) for v in fresh]))
    samea = apply(many(at(gen(s, raw), mul(c, b)), (u, lu), (a, la), (A0, la0)), src, valid)
    return intro_all([(a, N), (b, N), (A0, N), (B0, N), (u, N), (v, N), (j, q)], intros([src.f, second.f, A.f, B.f], pair(samea, sameb)))


def prove():
    fresh = vv(225, 4)
    perm = permutation(gens(fresh, at(residues(), *fresh)))
    print('translations', W.proofs, flush=True)
    lemma = gens([c, d], intros([LT(c, d), LT(d, q)], pair(pairs(), inject(perm))))
    return gens([N, q], intro(pos.f, pair(perm, lemma)))


if __name__ == '__main__':
    init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
