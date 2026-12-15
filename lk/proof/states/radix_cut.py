"""Cut a base K integer at a prescribed place. Shifting the cut and appending commute."""
from unpack_label import *


def ap(K, p, l):
    return add(mul(K, p), l)


def floor0(d, p, c):
    return AND(LE(mul(d, c), p), LT(p, mul(d, suc(c))))


def bothways(p, q):
    return AND(IF(p, q), IF(q, p))


def shift_bound(K, p, l, pk, ll):
    return D.under(K, ap(K, p, l), pk, p, l, ll, refl(ap(K, p, l)))


def prove():
    K, p, l, n, d, c, t, w = vv(4000, 8)
    Z, O = W.Z, W.O
    eq, adj, derive = setup_normal()
    pk, ll = map(hyp, [LT(Z, K), LT(l, K)])
    h = ap(K, p, l)
    small, big = shift_bound(K, p, l, pk, ll)

    def forward(n, lt):
        return lt_le(big, P.scale(K, D.discard(p, n, lt)))

    def reverse(n, ge):
        return le_le(P.scale(K, ge), small)
    a, b = hyp(LT(p, n)), hyp(LE(n, p))
    high = hyp(LT(h, mul(K, n)))
    low = hyp(LE(mul(K, n), h))
    up = gen(n, pair(pair(intro(a.f, forward(n, a)), intro(high.f, prove_by_contra(b.f, high, reverse(n, b)))),
                  pair(intro(b.f, reverse(n, b)), intro(low.f, prove_by_contra(a.f, forward(n, a), low)))))

    def move(n):
        return split(at(up, n))

    def rel(d, p):
        return floor0(d, p, c)
    x, y = map(hyp, [rel(d, p), rel(mul(K, d), h)])

    def go(x, rev):
        a, b = split(x)
        l1, h1 = pa(11, K, d, c), pa(11, K, d, suc(c))
        if rev:
            a, b = left(l1, a), H(h1, b)
        a = use(proj(move(mul(d, c))[1], rev), a)
        b = use(proj(move(mul(d, suc(c)))[0], rev), b)
        if not rev:
            a, b = left(flip(l1), a), H(flip(h1), b)
        return pair(a, b)
    shift = gens([d, c], pair(intro(x.f, go(x, 0)), intro(y.f, go(y, 1))))

    def one_l0(s):
        return trans(pa(12, O, s), pa(10, s))

    def head(t, w):
        return floor0(O, h, ap(K, t, w))

    def remove(pr, t, w):
        a, b = split(pr)
        lo = left(one_l0(ap(K, t, w)), a)
        hi = D.from_succ(h, ap(K, t, w), H(one_l0(suc(ap(K, t, w))), b))
        return D.anti(hi, lo)
    lw = hyp(LT(w, K))
    test = hyp(head(t, w))
    el, ep = same(K, h, pk, l, p, ll, refl(h), w, t, lw, remove(test, t, w))
    exact = pair(pair(left(flip(one_l0(h)), pa(15, h)), H(flip(one_l0(suc(h))), at(D.gt, h))),
              gens([t, w], intros([lw.f, test.f], pair(ep, el))))
    return gens([K, p, l], intros([pk.f, ll.f], pack(up, shift, exact)))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
