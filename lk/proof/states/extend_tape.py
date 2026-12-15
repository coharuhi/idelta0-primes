"""Append and restrict an adaptive choice tape, with no bound on a list of vertices."""
from review import *


def local0(K, J, L, i, d, p, h, x, F=selected):
    return AND(IF(EQ(i, J), LT(h, d)), IF(LT(i, J), review(K, L, i, d, p, h, x, F)))


def tape0(K, J, L, j, p, h, x, G=place, F=selected):
    a, d = vv(4043, 2)
    return every([(a, suc(J)), (d, suc(L))], [G(a, d)], local0(K, J, L, add(j, a), d, p, h, x, F))


def prove():
    K, J, L, j, p, h, x, l, w, r, t = vv(4045, 11)
    a, d = vv(4043, 2)
    Z, O = W.Z, W.O
    hs = laws0(K, J, L)
    pk, pl, unit, zero, total, grow, prev = map(hyp, hs)
    guards = [LT(j, J), LT(p, L), LT(h, L), LT(l, K), LT(w, K)]
    lj, lp, lh, ll, lw = map(hyp, guards)
    P0, H0 = ap(K, p, l), ap(K, h, w)
    cut0 = proj(apply(at(reuse.copy('radix_cut'), K, h, w), pk, lw), 0)
    review0 = apply(at(reuse.copy('review'), K, L, p, h, x, l, w), pk, lp, lh, ll, lw)
    old = hyp(tape0(K, J, L, suc(j), p, h, x))
    after = hyp(tape0(K, J, L, j, P0, H0, x))
    choice = hyp(selected(j, h, x, l, w))
    la, ld = map(hyp, [LT(a, suc(J)), LT(d, suc(L))])
    data = hyp(place(a, d))

    def loc(i, d):
        return local0(K, J, L, i, d, p, h, x)

    def loc1(i, d):
        return local0(K, J, L, i, d, P0, H0, x)

    def change(i, d, proof, rev):
        bound, checks = split(proof)
        sl = proj(proj(at(cut0, d), 0), rev)
        shifts = proj(at(proj(at(review0, i), 0), d), rev)
        eq, lt = hyp(EQ(i, J)), hyp(LT(i, J))
        return pair(intro(eq.f, use(sl, use(bound, eq))), intro(lt.f, use(shifts, use(checks, lt))))

    def first(e):
        u = use(inst(zero, d, ld), rw(flip(e), lambda i: place(i, d), data))
        end = hyp(EQ(j, J))
        clash = D.L(end, lj)
        checks = use(proj(proj(at(review0, j), 1), 1), choice)
        info = pair(intro(end.f, absurd(clash, pa(15, J), LT(H0, O))), intro(lj.f, checks))
        at0 = rw(flip(u), lambda k: loc1(j, k), info)
        return rw(trans(flip(pa(1, j)), lift(e, lambda k: add(j, k))), lambda i: loc1(i, d), at0)

    def later(pos):
        def do(t0, gap):
            e = trans(pa(3, t0, O), gap)
            st = use(at(D.pred, t0, J), D.L(flip(e), la))
            rel = rw(flip(e), lambda i: place(i, d), data)

            def take(lr, proof):
                pr, val = split(proof)
                small = use(many(old, (t0, lt_trans(st, at(D.gt, J))), (r, lr)), pr)
                info = change(add(suc(j), t0), r, small, 0)
                hit = trans(offset(j, t0), lift(e, lambda k: add(j, k)))
                return rw(hit, lambda i: loc1(i, d), rw(val, lambda u: loc1(add(suc(j), t0), u), info))
            return get(use(many(prev, (t0, st), (d, ld)), rel), r, take)
        return smooth.gap_le(O, a, t, use(pa(7, a), pos), do)
    forward = caseZero(a, first, later)
    idx = [(a, suc(J)), (d, suc(L))]
    top = intros([old.f, choice.f], intro_all(idx, intro(data.f, forward)))
    # Restrict. At a=J both antecedents for the shorter tape are false.
    one = use(many(after, (Z, at(D.zgt, J)), (O, D.bounded_succ(use(pa(7, L), pl)))), unit)
    hit = rw(pa(1, j), lambda i: loc1(i, O), one)
    last = use(proj(proj(at(review0, j), 1), 0), use(proj(hit, 1), lj))
    i = add(suc(j), a)

    def limit(e):
        big = D.L(pa(1, a), D.add_l(a, at(D.zgt, j)))
        high = H(pa(3, a, suc(j)), D.L(e, big))
        f, g = hyp(EQ(i, J)), hyp(LT(i, J))
        return pair(intro(f.f, absurd(H(f, high), pa(15, J), LT(h, d))),
                intro(g.f, absurd(g, weak_lt(high), review(K, L, i, d, p, h, x))))

    def smaller(lt):
        le, gr = split(use(many(grow, (a, lt), (d, ld)), data))
        info = use(many(after, (suc(a), add_lt(lt, O)), (mul(K, d), D.bounded_succ(le))), gr)
        return change(i, d, rw(flip(offset(j, a)), lambda n: loc1(n, mul(K, d)), info), 1)
    back = with_le(D.from_succ(a, J, la), smaller, limit)
    drop = intro(after.f, pair(intro_all(idx, intro(data.f, back)), last))
    return gens([K, J, L, x], intros(hs, intro_all([(j, J), (p, L), (h, L), (l, K), (w, K)],
                    pair(top, drop))))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    smooth.Z, smooth.O = W.Z, W.O
    emit_lk.finish(sys.argv[1], prove())
