"""A pointwise digit test on two packed integers. At the final digit it reduces to the requested choice."""
from places import *


def selected(j, h, x, l, w):
    return literal(212, [j, h, x, l], w)


def review(K, L, j, d, p, h, x, F=selected):
    s, t, l, w = vv(4030, 4)
    return every([(s, L), (t, L), (l, K), (w, K)],
                 [floor0(d, p, ap(K, s, l)), floor0(d, h, ap(K, t, w))], F(j, t, x, l, w))


def slots0(slots):
    return [(x, hyp(LT(x, b))) for x, b in slots]


def prove():
    K, L, j, d, p, h, x, a, b = vv(4034, 9)
    s, t, l, w = vv(4030, 4)
    Z, O = W.Z, W.O
    P0, H0 = ap(K, p, a), ap(K, h, b)
    idx = [(s, L), (t, L), (l, K), (w, K)]
    hs = [LT(Z, K), LT(p, L), LT(h, L), LT(a, K), LT(b, K)]
    pk, lp, lh, la, lb = map(hyp, hs)
    cut0 = reuse.copy('radix_cut')
    _, shift1, last1 = split(apply(at(cut0, K, p, a), pk, la), 3)
    _, shift2, last2 = split(apply(at(cut0, K, h, b), pk, lb), 3)

    def test(d, p, h):
        return review(K, L, j, d, p, h, x)
    old = hyp(test(d, p, h))
    after = hyp(test(mul(K, d), P0, H0))

    def move(proof, rev):
        d0, p0, h0 = (d, p, h) if rev else (mul(K, d), P0, H0)

        def read(pr, i, l, u):
            val = ap(K, i, l)
            want = floor0(d0, u, val)
            return want, use(proj(at(pr, d, val), 1 - rev), hyp(want))
        f, one = read(shift1, s, l, p0)
        g, two = read(shift2, t, w, h0)
        return intro(proof.f, intro_all(idx, intros([f, g], apply(many(proof, *slots0(idx)), one, two))))
    transfer = gen(d, pair(move(old, 0), move(after, 1)))
    src = hyp(test(O, P0, H0))
    dest = hyp(selected(j, h, x, a, b))
    hit = apply(many(src, (p, lp), (h, lh), (a, la), (b, lb)), proj(last1, 0), proj(last2, 0))
    f, g = map(hyp, [floor0(O, P0, ap(K, s, l)), floor0(O, H0, ap(K, t, w))])
    _, el = split(apply(at(proj(last1, 1), s, l), hyp(LT(l, K)), f))
    et, ew = split(apply(at(proj(last2, 1), t, w), hyp(LT(w, K)), g))
    want = rw(ew, lambda v: selected(j, t, x, l, v),
             rw(el, lambda i: selected(j, t, x, i, b), rw(et, lambda i: selected(j, i, x, a, b), dest)))
    one = pair(intro(src.f, hit), intro(dest.f, intro_all(idx, intros([f.f, g.f], want))))
    return gens([K, L, p, h, x, a, b], intros(hs, gen(j, pair(transfer, one))))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
