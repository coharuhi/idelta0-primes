"""One multiplication hash, integer arithmetic only."""
from common import *
import smooth as Y, polynomial as P, product as PP, collisions
from field import vv
import sys


def graph(n, Q, s, i, a):
    u, r, k = vv(2000, 3)
    v = mul(i, s)
    return Bex(u, suc(v), Bex(r, n, Bex(k, suc(u),
           AND(EQ(v, PP.write_pair(n, r, u)), EQ(u, PP.write_pair(Q, a, k))))))


def build():
    n, Q, s, i, a, b, d = vv(1980, 7)
    B = mul(n, Q)
    pn = hyp(LT(W.Z, n))
    pq = hyp(LT(W.Z, Q))
    pb = L(pa(9, n), D.mul_l(pn, pq))
    base = D.factor(pq, n)
    width = right(pa(12, Q, n), base)
    u, r, k, v, t, l, g, h = vv(1987, 8)

    def row(j, y):
        return graph(n, Q, s, j, y)

    def make(j):
        m = mul(j, s)
        x = V(1996)
        goal = Bex(x, Q, row(j, x))

        def split0(lu, lr, e):
            def split1(lk, la, f):
                return give(goal, a, la, intro_exists(row(j, a), [(u, lu), (r, lr), (k, lk)], pair(e, f)))
            return wrap_ex(at(use(at(D.div, Q), pq), u), [k, a], split1)
        return wrap_ex(at(use(at(D.div, n), pn), m), [u, r], split0)
    total = gen(i, make(i))

    def unique(lu, lr, lk, z):
        eq0, eq1 = split(z)

        def other(lv, lt, ll, y):
            eq2, eq3 = split(y)

            def same(pos, value, left, right, x, y, f, g):
                def piece(lo, hi, pr):
                    return PP.Parts(value, D.data(pos)[1], pos, (D.data(lo)[0], hi), (lo, None), pr)
                return piece(left, x, f).same(piece(right, y, g))
            _, rel = same(pn, mul(i, s), lr, lt, u, v, eq0, eq2)
            return same(pq, u, hyp(LT(a, Q)), hyp(LT(b, Q)), k, l, eq1, trans(rel, eq3))[0]
        return wrap_ex(hyp(row(i, b)), [v, t, l], other)
    uniq = wrap_ex(hyp(row(i, a)), [u, r, k], unique)
    uniq = gen(i, intro_all([(a, Q), (b, Q)], intros([row(i, a), row(i, b)], uniq)))
    # i and i+d are represented by quotients Qk+a and Ql+a.
    def collision(lu, lr, lk, z):
        eq0, eq1 = split(z)

        def other(lv, lt, ll, y):
            eq2, eq3 = split(y)

            def value(eqA, eqB, c, p):
                e = trans(eqA, lift(eqB, lambda a: PP.write_pair(n, p, a)))
                return trans(e, P.identity_eq(D.data(e)[1], add(mul(n, a), PP.write_pair(B, p, c))))
            e1 = value(eq0, eq1, k, r)
            e2 = value(eq2, eq3, l, t)
            D0 = mul(d, s)
            small = PP.write_pair(B, r, k)
            large = PP.write_pair(B, t, l)
            relation = P.link(flip(e2), P.identity_eq(mul(add(i, d), s), add(mul(i, s), D0)),
                         lift(e1, lambda x: add(x, D0)), pa(2, mul(n, a), small, D0))
            order = cancel_left(relation, large, add(small, D0))
            low = le_le(D.in_sum(mul(B, k), r), right(flip(order), D.in_sum(small, D0)))
            up = D.under(B, large, pb, l, t, lt_le(lt, width), refl(large))[1]
            lower = hyp(LT(l, k))
            false = le_lt(le_le(D.times_l(pb, D.discard(l, k, lower)), low), up)
            rising = prove_by_contra(lower.f, false, pa(15, mul(B, suc(l))))

            def gap0(g, g0):
                more = combine(lift(g0, lambda j: PP.write_pair(B, t, j)), order)
                more = combine(P.identity_eq(add(mul(B, k), PP.write_pair(B, t, g)), D.data(more)[0]),
                    more, pa(2, mul(B, k), r, D0))
                gap_eq = cancel_left(more, PP.write_pair(B, t, g), add(r, D0))

                def remain(h, h0):
                    bound = right(h0, right(pa(3, h, r), D.in_sum(h, r)))
                    short = lt_le(add_lt(lt, h), D.plus_l(n, bound))
                    rel = P.link(lift(flip(h0), lambda z: add(D0, z)), P.identity_eq(add(D0, add(r, h)), add(add(r, D0), h)),
                             lift(flip(gap_eq), lambda z: add(z, h)), pa(2, mul(B, g), t, h))
                    price = le_le(D.factor(pb, g), D.in_sum(mul(B, g), add(t, h)))
                    return intro_exists(collisions.bad(n, B, d, s), [(g, D.bounded_succ(right(flip(rel), price))),
                              (add(t, h), short)], rel)
                return Y.gap_le(r, n, h, weak_lt(lr), remain)
            return Y.gap_le(k, l, g, rising, gap0)
        return wrap_ex(hyp(row(add(i, d), a)), [v, t, l], other)
    hit = wrap_ex(hyp(row(i, a)), [u, r, k], collision)
    hit = gens([i, d], intro_all([(a, Q)], intros([row(i, a), row(add(i, d), a)], hit)))
    return gens([n, Q], intros([pn.f, pq.f], gen(s, pack(total, uniq, hit))))


if __name__ == '__main__':
    setup(sys.argv[1])
    Y.Z, Y.O = W.Z, W.O
    P.init()
    W.finish(build())
