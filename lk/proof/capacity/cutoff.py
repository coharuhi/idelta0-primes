"""One more active leaf, by a single invariant on two packed paths."""
import sys
import write as W
from write import *
from arithmetic import pa, basics, lt_trans, add_lt, tri
import blocks as bl
from blocks import read, instantiate, take3, tag_for, block
from digits import lift, combine
import digits as D
import places


def setup():
    global h, B, U, VV, a, x, y, d, j, v, w, O, Z, xp, T
    bl.setup()
    h, B, U, VV, a, x, y, d, j, v, w = bl.h, bl.B, bl.U, bl.VV, bl.a, bl.x, bl.y, bl.d, bl.j, bl.v, bl.w
    O, Z = W.O, W.Z
    xp, T = V(16), V(130)


def test(t, n):
    if not occupied:
        return R(t, n)
    u = V(133)
    return Bex(u, n, R(u, t))


def move(t, r, s):
    active = AND(test(t, V(131)), LT(suc(r), B))
    return OR(AND(active, EQ(suc(r), s)), AND(-active, EQ(r, s)))


def pad(c):
    return OR(AND(LT(a, c), move(a, x, y)), AND(-LT(a, c), EQ(x, y)))


def J0(k, r, s):
    return OR(AND(-LT(T, k), EQ(r, s)), AND(LT(T, k), move(T, r, s)))


def J(k, r, s):
    # At t=0 the old run stays at zero whenever it starts at zero.
    return AND(J0(k, r, s), IF(EQ(T, Z), EQ(r, Z)))


def statement(P, Q, s):
    return A(a, Ball(x, B, Ball(y, B, Ball(xp, B, Ball(d, B, chain(J(mul(a, s), x, xp), P,
        instantiate(Q, a, xp, d), J(mul(suc(a), s), y, d)))))))


def close(H):
    for f in reversed([x, y, xp, d]):
        H = gen(f, intro(LT(f, B), H))
    return gen(a, H)


def inject(proof, target, left):
    _, p, q = W.expr[target]
    assert proof.f == (p if left else q)
    return Fact(target, proof.ctx, line('or', line('w', proof.n, q if left else p), p, q))


def either(p, left, right):
    _, f, g = W.expr[p.f]
    return cases(p, left(hyp(f)), right(hyp(g)))


def base(uniq):
    lx, ly, ld = map(hyp, [LT(x, B), LT(y, B), LT(d, B)])
    c = J0(suc(a), y, d)
    pre = hyp(J(mul(a, O), x, xp))
    raw, zero = split(pre)
    start = rw(pa(10, a), lambda k: J0(k, x, xp), raw)
    P = hyp(pad(T))
    Q = hyp(instantiate(pad(suc(T)), a, xp, d))

    def take(r, act, lt):
        _, f, g = W.expr[r.f]
        ans = proj(hyp(f if act else g), 1)
        if act:
            bad = absurd(lt, proj(hyp(g), 0), ans.f)
            return cases(r, ans, bad)
        bad = absurd(proj(hyp(f), 0), lt, ans.f)
        return cases(r, bad, ans)

    def before(lt):
        ta = lt_trans(lt, at(gt, T))
        eq = take(start, True, without(lt))
        first = take(P, True, lt)
        second = rw(flip(eq), lambda r: move(a, r, d), take(Q, True, ta))
        same = apply(inst(inst(inst(at(uniq, a), x, lx), y, ly), d, ld), first, second)
        return inject(pair(use(at(disc, a, T), lt), same), c, True)

    def here(eq):
        low = rw(flip(eq), lambda i: -LT(T, i), pa(15, T))
        same = take(start, True, low)
        inactive = take(P, False, rw(flip(eq), lambda i: -LT(i, T), pa(15, T)))
        lt = rw(flip(eq), lambda i: LT(i, suc(T)), at(gt, T))
        step = take(Q, True, lt)
        eq2 = trans(flip(same), inactive)
        changed = rw(eq2, lambda i: move(T, i, d), rw(eq, lambda i: move(i, xp, d), step))
        return inject(pair(rw(eq, lambda i: LT(i, suc(a)), at(gt, a)), changed), c, False)

    def after(lt):
        init = take(start, False, lt)
        l = take(P, False, without(lt))
        r = take(Q, False, use(at(disc, T, a), lt))
        end = rw(r, lambda t: move(T, y, t), rw(l, lambda t: move(T, t, xp), init))
        return inject(pair(lt_trans(lt, at(gt, a)), end), c, False)

    def without(lt):
        _, l, r = W.expr[lt.f]
        bad = LT(r, l)
        return cut(pa(15, l), contrapose(lt_trans(lt, hyp(bad)), bad))
    ans = tri(a, T, before, here, after)
    empty = hyp(EQ(T, Z))
    inactive = take(P, False, rw(flip(empty), lambda i: -LT(a, i), pa(5, a)))
    preserve = intro(empty.f, trans(flip(inactive), use(zero, empty)))
    ans = rw(flip(pa(10, suc(a))), lambda t: J(t, y, d), pair(ans, preserve))
    return close(intros([pre.f, P.f, Q.f], ans))


def next_layer(P, Q, b, s, prev):
    r, u, t, e, g, m, n, o = [V(k) for k in range(31, 39)]
    P1, Q1 = block(P, b), block(Q, b)
    lx, ly, lxp, ld = map(hyp, [LT(k, B) for k in [x, y, xp, d]])
    big = mul(h, s)
    pre = hyp(J(mul(a, big), x, xp))
    p, q = hyp(P1), hyp(instantiate(Q1, a, xp, d))
    ah = mul(a, h)

    def slot(k):
        return mul(add(ah, k), s)

    def compare(le, left, lg, right):
        f1, tr1, last1 = split(left, 3)
        f2, tr2, last2 = split(right, 3)

        def result(k):
            return Ball(v, B, Ball(w, B, chain(read(e, k, v), read(g, k, w), J(slot(k), v, w))))

        def claim(k):
            return IF(LT(k, suc(h)), result(k))
        lv, lw = hyp(LT(v, B)), hyp(LT(w, B))

        def same(word, bnd, k, ok, c, lc, pc, u, lu, pu):
            F = inst(inst(single, word, bnd), k, ok)
            return apply(inst(inst(F, c, lc), u, lu), pc, pu)
        a0 = hyp(LT(Z, suc(h)))
        p1, p2 = hyp(read(e, Z, v)), hyp(read(g, Z, w))
        one1 = same(e, le, Z, a0, x, lx, f1, v, lv, p1)
        one2 = same(g, lg, Z, a0, xp, lxp, f2, w, lw, p2)

        def abstract(P1, P2, ans):
            return gen(v, intro(lv.f, gen(w, intros([lw.f, P1.f, P2.f], ans))))
        e0 = trans(lift(pa(1, ah), lambda z: mul(z, s)), pa(11, a, h, s))
        init = rw(flip(e0), lambda z: J(z, x, xp), pre)
        init = rw(one2, lambda z: J(slot(Z), v, z), rw(one1, lambda z: J(slot(Z), z, xp), init))
        start = intro(a0.f, abstract(p1, p2, init))
        bound = hyp(LT(suc(j), suc(h)))
        jh = use(at(pred, j, h), bound)
        ih = use(hyp(claim(j)), lt_trans(jh, at(gt, h)))
        u1, u2 = hyp(read(e, suc(j), v)), hyp(read(g, suc(j), w))

        def left_edge(lr, lu, pr, pu, rt, step1):
            def right_edge(lm, ln, pm, pn, ro, step2):
                inputs = apply(inst(inst(ih, r, lr), m, lm), pr, pm)
                time = add(ah, j)
                one = rw(rt, lambda tm: instantiate(P, tm, r, u), step1)
                two = rw(ro, lambda tm: instantiate(Q, tm, m, n), step2)
                child = inst(inst(inst(inst(at(prev, time), r, lr), u, lu), m, lm), n, ln)
                out = apply(child, inputs, one, two)
                en = lift(pa(2, ah, j, O), lambda z: mul(z, s))
                adj = rw(en, lambda z: J(z, u, n), out)
                e1 = same(e, le, suc(j), bound, u, lu, pu, v, lv, u1)
                e2 = same(g, lg, suc(j), bound, n, ln, pn, w, lw, u2)
                return rw(e2, lambda t: J(slot(suc(j)), v, t), rw(e1, lambda t: J(slot(suc(j)), t, n), adj))
            return take3(inst(tr2, j, jh), m, n, o, right_edge)
        curr = take3(inst(tr1, j, jh), r, u, t, left_edge)
        step = intro(bound.f, abstract(u1, u2, curr))
        done = use(at(induction(j, claim(j), start, step), h), at(gt, h))
        final = apply(inst(inst(done, y, ly), d, ld), last1, last2)
        # a*h + h = (a+1)*h
        move1 = combine(pa(12, suc(a), h), pa(14, h, a, O),
                      lift(pa(12, h, a), lambda z: add(z, mul(h, O))),
                      lift(pa(10, h), lambda z: add(ah, z)))
        eh = trans(lift(flip(move1), lambda z: mul(z, s)), pa(11, suc(a), h, s))
        return rw(eh, lambda z: J(z, y, d), final)
    ans = get(p, e, lambda le, u: get(q, g, lambda lg, vv: compare(le, u, lg, vv)))
    return close(intros([pre.f, p.f, q.f], ans))
