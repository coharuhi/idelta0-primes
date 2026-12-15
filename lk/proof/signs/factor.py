"""One Horner trace is at once the value and the quotient coefficients."""
import slots as S
from slots import *
from curves import nzsum


def init_factor(path, source='horner'):
    global h, q, K, Z, O, read, k, P1, Q1, A1, B1, C1, D1, X1, Y1, t, x, j, horner, exist, uniq, full
    S.init_slots(path)
    h, q, K, Z, O, read = S.h, S.q, S.K, S.Z, S.O, S.read
    k, P1, Q1, A1, B1, C1, D1, X1, Y1, t, x, j = vv(970, 12)
    full = unpacked(source)
    horner = full if source == 'horner' else proj(full, 0)
    _, exist, uniq = split(horner, 3)


def relation(i, A, X, C, t, x):
    return (X, suc(i)), plus((A, suc(i)), times(plus(x, t), (C, i)))


def factor():
    P, A, X, C = P1, A1, X1, C1
    hs = [trace(P, t, A, suc(k)), trace(P, x, X, suc(k)), trace(A, x, C, k)]
    (a, b), (d, e), (r, s) = map(lambda v: split(hyp(v)), hs)

    def val(i):
        return relation(i, A, X, C, t, x)

    def claim(i):
        return IF(LT(i, suc(k)), rel(*val(i)))

    def advance(i, bound, prev=None):
        le = D.from_succ(i, k, bound)
        ih = le_lt(le, hyp(LT(k, h)))
        inds = [(i, lt_trans(ih, at(D.gt, h))), (suc(i), add_lt(ih, O))]
        if prev is not None:
            inds.append((j, lt_trans(at(D.gt, j), inds[0][1])))
        p = Words(inds, [t, x])
        ai, xi, ci = [p.digit((Word, i)) for Word in (A, X, C)]
        coef = p.digit((P, suc(i)))
        ea = p.step(i, P, A, t, inst(b, i, bound))
        ex = p.step(i, P, X, x, inst(e, i, bound))
        xi1 = plus(coef, times(x, xi))
        ai1 = plus(coef, times(t, ai))
        target = plus(ai1, times(plus(x, t), ci))
        if prev is None:
            xx = trans(p.same(Z, X, P, d), flip(p.same(Z, A, P, a)))
            cc = p.same(Z, C, A, r)
        else:
            before, less = prev
            xx = p.extract(*val(j), before)
            cc = p.step(j, A, C, x, inst(s, j, less))
        moved = p.vary('+', p.vary('*', xx, x, 1), coef, 1)
        coeff = p.vary('+', p.vary('*', cc, plus(x, t), 1), ai1, 1)
        lhs = p.normend(moved)
        rhs = p.normend(coeff)
        tail = p.vary('+', ea, times(plus(x, t), ci))
        out = combine(ex, moved, p.eq(lhs, rhs), flip(coeff), flip(tail))
        return p.finish(p.write(*val(i), out))
    base = intro(LT(Z, suc(k)), advance(Z, at(D.zgt, k)))
    cond = hyp(LT(suc(j), suc(k)))
    less = use(at(D.pred, j, k), cond)
    previous = use(hyp(claim(j)), lt_trans(less, at(D.gt, k)))
    step = intro(cond.f, advance(suc(j), cond, (previous, less)))
    result = inst(induction(j, claim(j), base, step), k, at(D.gt, k))
    return close([(k, h), (P, K), (A, K), (X, K), (C, K), (t, q), (x, q)], result, hs)


def undo():
    P, Q, A, B = P1, Q1, A1, B1
    hs = [trace(P, t, A, k), trace(Q, t, B, k), pre(suc(k), A, B)]
    (a, c), (b, d) = map(lambda v: split(hyp(v)), hs[:2])
    equal = hyp(hs[2])
    p = Words([(Z, at(D.zgt, h))])
    first = combine(flip(p.same(Z, A, P, a)), p.same(Z, A, B, inst(equal, Z, at(D.zgt, k))), p.same(Z, B, Q, b))

    def I(i):
        return IF(LT(i, suc(k)), eq(i, P, Q))
    z = intro(LT(Z, suc(k)), p.finish(p.write_same(Z, P, Q, first)))
    i = V(921)
    cond = hyp(LT(suc(i), suc(k)))
    less = use(at(D.pred, i, k), cond)
    ih = lt_le(less, D.from_succ(k, h, hyp(LT(k, suc(h)))))
    p = Words([(i, lt_trans(ih, at(D.gt, h))), (suc(i), add_lt(ih, O))], [t])
    earlier = p.same(i, A, B, inst(equal, i, lt_trans(less, at(D.gt, k))))
    current = p.same(suc(i), A, B, inst(equal, suc(i), cond))
    l = p.step(i, P, A, t, inst(c, i, less))
    r = p.step(i, Q, B, t, inst(d, i, less))
    val = p.via(p.digit((P, suc(i))), p.add(combine(flip(l), current, r), p.vary('*', earlier, t, 1)),
              p.digit((Q, suc(i))))
    step = intro(cond.f, p.finish(p.write_same(suc(i), P, Q, val)))
    return close([(k, suc(h)), (P, K), (Q, K), (A, K), (B, K), (t, q)], induction(i, I(i), z, step), hs)


def agree(P, Q, x, k):
    a, b = V(990), V(991)
    return bindwords(K, [a, b], conj(trace(P, x, a, k), trace(Q, x, b, k), eq(k, a, b)))


def exists(P, t, k, lk):
    return inst(many(exist, code(P), alphabet(t)), k, lk)


def descend(fact):
    P, Q, A, B, X, Y, C, Dd = P1, Q1, A1, B1, X1, Y1, C1, D1
    vs = [(k, h), (P, K), (Q, K), (A, K), (B, K), (t, q), (x, q)]
    hs = [trace(P, t, A, suc(k)), trace(Q, t, B, suc(k)), eq(suc(k), A, B),
        -EQ(x, t), agree(P, Q, x, suc(k))]
    al, bl, at_, neq, upper = map(hyp, hs)
    lk = hyp(LT(k, h))
    ik = lt_trans(lk, at(D.gt, h))
    target = agree(A, B, x, k)

    def witnesses(lx, ly, top, lc, ca, ld, db):
        pu, qv, last_ = split(top, 3)

        def formula(P, A, X, C, t1, t2, t3):
            return apply(many(fact, (k, lk), *map(code, [P, A, X, C]), alphabet(t), alphabet(x)), t1, t2, t3)
        eq1 = formula(P, A, X, C, al, pu, ca)
        eq2 = formula(Q, B, Y, Dd, bl, qv, db)
        p = Words([(k, ik), (suc(k), add_lt(lk, O))], [x, t])
        z = p.same(suc(k), X, Y, last_)
        ab = p.same(suc(k), A, B, at_)
        l = p.extract(*relation(k, A, X, C, t, x), eq1)
        r = p.extract(*relation(k, B, Y, Dd, t, x), eq2)
        u, v = p.digit((C, k)), p.digit((Dd, k))
        f = plus(x, t)
        join = p.via(times(f, u), p.add(combine(flip(l), z, r), ab), times(f, v))
        value = p.cancel(f, u, v, nzsum(p, x, t, neq), join)
        result = intro_exists(target, [(C, lc), (Dd, ld)], pack(ca, db, p.finish(p.write_same(k, C, Dd, value))))
        for h_ in [lx, ly, lc, ld]:
            result = cut(h_, result)
        return result
    ans = wrap_ex(upper, [X, Y], lambda *a: get(exists(A, x, k, ik), C,
            lambda *b: get(exists(B, x, k, ik), Dd, lambda *d: witnesses(*a, *b, *d))))
    return close(vs, ans, hs)


def prove():
    f = factor()
    return theorem(pack(horner, f, undo(), descend(f)))


if __name__ == '__main__':
    init_factor(sys.argv[1])
    W.finish(prove())
