"""When one translated block is added disjointly, compare counts along aligned prefixes."""
from columns import *
import counts as CT
from blocks_of_terms import choose_all
from linearorder import every


def run(fn):
    CT.init0(sys.argv[1])
    previous.cache_clear()
    emit_lk.finish(sys.argv[1], fn())


def generic(A, B, T, n, m, c):
    O, Z = W.O, W.Z
    j, k, i, r, a, b, d, u, v, w = vv(2960, 10)
    C, H, E = CT.Count(n, A), CT.Count(n, B), CT.Count(m, T)
    relation = hyp(difference(n, m, c, A, B, T))
    idx = [(a, C.bound), (b, C.bound), (d, E.bound)]

    def bits(j, k):
        return [C.val(j, a), H.val(j, b), E.val(k, d)]

    def total(j, k):
        return every(idx, bits(j, k), EQ(a, add(b, d)))

    def wrap(j, k, p):
        return intro_all(idx, intros(bits(j, k), p))

    def cut_at(j, k):
        return Ball(i, m, iff(LT(i, k), LT(add(c, i), j)))

    def inv(j):
        return IF(LE(j, n), every([(k, suc(m))], [cut_at(j, k)], total(j, k)))

    def close(j, p):
        return intro(LE(j, n), intro_all([(k, suc(m))], intro(cut_at(j, k), p)))
    lk = hyp(LT(k, suc(m)))
    km = last_le(lk)

    def base_zero(e):
        ea, eb = C.initial(a), H.initial(b)
        gc = rw(flip(e), lambda y: E.val(y, d), hyp(E.val(k, d)))
        ed = cut(gc, E.initial(d))
        return combine(ea, flip(pa(1, Z)), flip(P.both(eb, ed, add)))

    def nonempty(pk):
        witness = law(hyp(cut_at(Z, k)), Z, lt_le(pk, km))
        return absurd(use(proj(witness, 0), pk), pa(5, add(c, Z)), EQ(a, add(b, d)))
    seed = close(Z, wrap(Z, k, caseZero(k, base_zero, nonempty)))
    more = hyp(LE(suc(j), n))
    lj = lt_le(max0(j), more)
    old = use(hyp(inv(j)), weak_lt(lj))
    boundary = hyp(cut_at(suc(j), k))
    subset, delta = split(inst(relation, j, lj))
    address = Bex(r, m, EQ(j, add(c, r)))

    def evaluate(k0, limit, prior, extra=None):
        # If k0=k there is no inserted digit. Otherwise k=k0+1.
        def take(bounds, values):
            lu, lv, lw = bounds
            pu, pv, pw = values
            ih = law(old, k0, limit, prior, u, lu, v, lv, w, lw, pu, pv, pw)

            def advance(ha, hb, ht):
                ea = cut(pu, C.step(j, lj, a, u, lu, ha))
                eb = cut(pv, H.step(j, lj, b, v, lv, hb))
                if extra is None:
                    ed = trans(refl(d), flip(pa(1, d)))
                else:
                    l0, e0, _, _ = extra
                    ed = E.step(k0, l0, d, w, lw, ht)
                    ed = cut(rw(flip(e0), lambda t: E.val(t, d), hyp(E.val(k, d))), cut(pw, ed))
                aa = O if ha.f == A(j) else Z
                bb = O if hb.f == B(j) else Z
                dd = O if ht is not None and ht.f == T(k0) else Z
                return combine(ea, lift(ih, lambda z: add(z, aa)), eq(add(add(v, w), aa), add(add(v, bb), add(w, dd))), flip(P.both(eb, ed, add)))

            def flag(ht):
                def positive(hb):
                    ha = use(subset, hb)
                    if ht is not None and ht.f == T(k0):
                        l0, _, at0, _ = extra
                        tag = give(placed(m, c, T, j), k0, l0, pair(at0, ht))
                        return absurd(hb, proj(use(proj(delta, 1), tag), 1), EQ(a, add(b, d)))
                    return advance(ha, hb, ht)

                def negative(nb):
                    if ht is not None and ht.f == T(k0):
                        l0, _, at0, _ = extra
                        tag = give(placed(m, c, T, j), k0, l0, pair(at0, ht))
                        return advance(proj(use(proj(delta, 1), tag), 0), nb, ht)
                    found = use(proj(delta, 0), pair(hyp(A(j)), nb))

                    def clash(lr, g):
                        r = V(2974)
                        if extra is None:
                            return absurd(give(address, r, lr, proj(g, 0)), hyp(-address), -EQ(Z, Z))
                        fix = cancel_left(trans(flip(proj(g, 0)), extra[2]), r, k0)
                        return absurd(rw(fix, T, proj(g, 1)), ht, -EQ(Z, Z))
                    absent = prove_by_contra(A(j), refl(Z), get(found, V(2974), clash))
                    return advance(absent, nb, ht)
                return by_cases(B(j), positive, negative)
            return flag(None) if extra is None else by_cases(T(k0), flag, flag)
        prefix = [(u, at(C.exists, j)), (v, at(H.exists, j))]
        if extra is None:
            def same(ls, vs):
                return take([*ls, hyp(LT(d, E.bound))], [*vs, hyp(E.val(k, d))])
            # Use d as the previous count without introducing a second witness.
            w = d
            return choose_all(prefix, same)
        w = V(2969)
        return choose_all([*prefix, (w, at(E.exists, k0))], take)
    li = hyp(LT(i, m))

    def none(no):
        hit = inst(boundary, i, li)
        ci = add(c, i)
        bad = hyp(EQ(ci, j))
        miss = prove_by_contra(bad.f, give(address, i, li, flip(bad)), no)
        low = use(proj(hit, 0), hyp(LT(i, k)))
        earlier = with_le(last_le(low), lambda lt: lt, lambda e: absurd(e, miss, LT(ci, j)))
        converse = use(proj(hit, 1), lt_trans(hyp(LT(ci, j)), max0(j)))
        pre = intro_all([(i, m)], equiv(LT(i, k), LT(ci, j), earlier, converse))
        return evaluate(k, lk, pre)

    def present(lr, at0):
        rk = use(proj(inst(boundary, r, lr), 1), L(at0, max0(j)))
        sr = D.discard(r, k, rk)
        bad = hyp(LT(suc(r), k))
        bound = use(proj(inst(boundary, suc(r), lt_le(bad, km)), 0), bad)
        same = combine(flip(pa(2, c, r, O)), flip(lift(at0, suc)))
        neg = prove_by_contra(bad.f, bound, same_le(flip(same)))
        fix = D.anti(sr, neg)
        left = D.H(flip(at0), D.add_l(c, hyp(LT(i, r))))
        right = prove_by_contra(LE(r, i), hyp(LT(add(c, i), j)), D.left(flip(at0), D.plus_l(c, hyp(LE(r, i)))))
        pre = intro_all([(i, m)], equiv(LT(i, r), LT(add(c, i), j), left, right))
        return evaluate(r, lt_trans(lr, max0(m)), pre, (lr, fix, at0, True))
    step = close(suc(j), wrap(suc(j), k, by_cases(address, lambda p: get(p, r, present), none)))
    proved = use(at(induction(j, inv(j), seed, step), n), pa(15, n))
    inside = hyp(LE(add(c, m), n))
    before = both_true(li, lt_le(D.add_l(c, li), inside))
    full = law(proved, m, max0(m), intro_all([(i, m)], before))
    after = hyp(LE(n, c))
    outside = prove_by_contra(LT(add(c, i), n), hyp(LT(add(c, i), n)), le_le(after, D.in_sum(c, i)))
    empty = law(proved, Z, at(D.zgt, m), intro_all([(i, m)], both_false(pa(5, i), outside)))

    def finish(ld, h):
        value = law(empty, a, hyp(LT(a, C.bound)), b, hyp(LT(b, C.bound)), d, ld, *map(hyp, bits(n, Z)[:2]), h)
        return combine(value, lift(law(E.zero, d, ld, h), lambda t: add(b, t)), pa(1, b))
    same = intro_all(idx[:2], intros(bits(n, Z)[:2], get(at(E.exists, Z), d, finish)))
    return intro(relation.f, pair(intro(inside.f, full), intro(after.f, same)))


def prove():
    n, m, c = vv(2970, 3)
    return gens([*CT.frm, n, m, c], intros([*CT.guards, LE(n, CT.high), LE(m, CT.high)],
             generic(lambda i: R(i, W.Z), lambda i: R(i, W.O), lambda i: R(i, twice(W.O)), n, m, c)))


if __name__ == '__main__':
    run(prove)
