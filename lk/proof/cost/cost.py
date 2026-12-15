"""One size condition each for height and radix, and a score threshold."""
from actual import *
from locate import guards_of
import weighted as C
from functools import cache


def bounds(q, n, p1):
    # Compare expressions in q,n,1 to q^e with the exponent kept external.
    @cache
    def pw(j):
        if j == 0:
            return W.O
        if j == 1:
            return q
        return mul(q, pw(j - 1))

    @cache
    def law(j, k):
        if not k:
            return pa(10, pw(j))
        if not j:
            return trans(pa(12, W.O, pw(k)), pa(10, pw(k)))
        if j == 1:
            return refl(pw(k + 1))
        return trans(pa(11, q, pw(j - 1), pw(k)), lift(law(j - 1, k), lambda a: mul(q, a)))

    @cache
    def rise(j, k):
        assert j <= k
        if j == k:
            return pa(15, pw(j))
        a = weak_lt(p1) if not j else D.factor(at(D.zgt, n), pw(j))
        return le_le(a, rise(j + 1, k))

    @cache
    def cost(t):
        if t == W.O:
            return 0, pa(15, W.O)
        if t == q:
            return 1, pa(15, q)
        if t == n:
            return 1, weak_lt(at(D.gt, n))
        op, x, y = W.expr[t]
        j, l = cost(x)
        k, r = cost(y)
        if op == '*':
            return j + k, right(law(j, k), prod_bound(l, r))
        assert op == '+'
        m = max(j, k)
        a = plus_bounds(le_le(l, rise(j, m)), le_le(r, rise(k, m)))
        # q >= 2. Thus two terms bounded by q^m sum to at most q^(m+1).
        one = W.O
        p2 = D.discard(one, q, p1)
        p = pw(m)
        doubled = combine(distribute_right(one, one, p),
                        eqop(trans(pa(12, one, p), pa(10, p)), trans(pa(12, one, p), pa(10, p)), add))
        top = left(doubled, prod_bound(p2, pa(15, p)))
        return m + 1, right(law(1, m), le_le(a, top))

    @cache
    def exact(t):
        if t == q:
            return 1, refl(q)
        op, x, y = W.expr[t]
        assert op == '*'
        l, pr = exact(x)
        r, ps = exact(y)
        return l + r, trans(eqop(pr, ps, mul), law(l, r))

    def compare(t, z):
        j, lower = cost(t)
        k, upper = exact(z)
        return right(flip(upper), le_le(lower, rise(j, k)))
    return compare


def clearance(n, ypos, d, D0, margin):
    # 2dD^2 <= (4+2d)D^2 <= y(4+2d)D^2 < n.
    head = twice(twice(W.O))
    left0 = twice(d)
    scale = mul(D0, D0)
    small = right(pa(3, left0, head), D.in_sum(left0, head))
    row = mul(add(head, left0), scale)
    le = le_le(prod_bound(small, pa(15, scale)), D.factor(ypos, row))
    return left(distribute_right(d, d, scale), le_le(le, weak_lt(margin)))


def threshold():
    n, v, d, w, z = vs(3770, 5)
    advantage = LE(add(mul(d, v), twice(v)), mul(d, w))
    low = LE(mul(d, z), mul(suc(d), mul(n, v)))
    cap = add(mul(n, v), mul(d, z))
    dst = mul(mul(d, n), w)
    x = plus_bounds(pa(15, mul(n, v)), hyp(low))
    y = P.scale(n, hyp(advantage))
    fixed = P.adjust(x, cap, D.data(y)[1])
    return gens([n, v, d, w, z], intros([advantage, low], P.adjust(le_le(fixed, y), cap, dst)))


def successful(hyp0, adv):
    # The input score hypothesis need only ensure that real restrictions
    # pass when their row value reaches the stated threshold.
    n, scale, d, bank, B, m, y = C.n, C.scale, C.d, C.bank, C.B, C.m, C.y
    i, j, k, w = map(V, [506, 2600, 2601, 3703])

    def graph(tag, *args):
        return R(address(tag, args), W.Z)

    def restriction(w):
        return graph(26, y, i, w)

    def passing(w):
        return graph(27, y, i, w)
    ly, li, lj, lk = map(hyp, [LT(y, C.a.Y), LT(i, m), LT(j, B), LT(k, B)])
    raw = inst(many(hyp(hyp0), (y, ly), (i, li)), j, lj)
    flag = -W.expr[raw.f][1]
    obs = inst(use(raw, hyp(flag)), k, lk)
    row = -W.expr[obs.f][1]
    f = Bex(w, bank, AND(restriction(w), -passing(w)))
    v = mul(suc(d), mul(n, scale))
    reason = LE(v, mul(d, k))
    premise = Ball(y, C.a.Y, Ball(i, m, Ball(k, B, IF(row, Ball(w, bank, chain(restriction(w), reason, passing(w)))))))
    provided = use(many(hyp(premise), (y, ly), (i, li), (k, lk)), hyp(row))

    def witness(lw, info):
        real, failed = split(info)
        ok = apply(inst(provided, V(3791), lw), real, hyp(reason))
        lt = prove_by_contra(reason, ok, failed)
        return apply(at(threshold(), n, scale, d, C.mean, k), adv, weak_lt(lt))
    target = W.expr[obs.f][2]
    first, last = W.expr[target][1:]

    def introduce(p, left0):
        return Fact(target, p.ctx, W.line('or', W.line('w', p.n, last if left0 else first), first, last))
    zero = use(proj(hyp(flag), 1), hyp(-f))
    one = use(proj(hyp(flag), 0), hyp(f))
    full = pair(one, get(hyp(f), V(3791), witness))
    assert (zero.f, full.f) == (first, last)
    out = decide(f, introduce(full, False), introduce(zero, True))
    out = gen(k, intros([lk.f, row], out))
    out = gen(j, intros([lj.f, flag], out))
    return premise, intro_all([(y, C.a.Y), (i, m)], out)


def build(depth):
    n, q, rad, m, frame = C.n, C.q, C.rad, C.m, C.frame
    hs, pr = guards_of(at(reuse.copy('weighted' + str(1 << depth)), *C.params))
    assert len(hs) == 57
    size = mul(mul(m, m), mul(m, m))
    fits = LT(size, C.B)
    compare = bounds(q, n, proj(hyp(hs[0]), 0))
    guards = {23: clearance(n, C.a.py, C.h, C.d, hyp(hs[8]))}
    for idx in [7, 10, *range(11, 22), *range(24, 30), *range(39, 55)]:
        f = hs[idx]
        _, a, b = W.expr[abs(f)]
        if f > 0:
            assert b == C.B
            guards[idx] = le_lt(compare(a, size), hyp(fits))
        else:
            assert a == frame[2]
            guards[idx] = le_le(compare(b, m), hyp(hs[9]))
    advantage = LE(add(mul(C.d, C.scale), twice(C.scale)), mul(C.d, C.mean))
    adequacy, guards[22] = successful(hs[22], hyp(advantage))
    for j, f in guards.items():
        assert hs[j] == f.f, (j, show(hs[j]), show(f.f))
        pr = cut(f, pr)
    keep = [f for j, f in enumerate(hs) if j not in guards]
    return gens(C.params, intros([*keep, fits, advantage, adequacy], pr))


if __name__ == '__main__':
    depth = int(sys.argv[2])
    C.init0(sys.argv[1], depth)
    W.finish(build(depth))
