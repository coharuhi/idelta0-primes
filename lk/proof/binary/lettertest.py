"""One transition in two synchronized strings. The word uses radix 16, the trace radix K."""
from wordplaces import *
from review import every, many, slots0, ap, floor0, literal
from unpack_label import same
from unique_tape import divide0


def letter(l, x, y):
    from tree_blocks import sums
    sums.Z, sums.O = W.Z, W.O
    return literal(221, [l, x], y)


def wordsize(d):
    return rep(d, 2)


def bounds(K, D0, T):
    return wordsize(D0), mul(K, T)


def test_slots(K, D0, T):
    p, r, l, x, y = vv(3660, 5)
    wmax, hmax = bounds(K, D0, T)
    return [(p, wmax), (r, hmax), (l, num(16)), (x, K), (y, K)]


def tests(K, D0, T, d, v, w, h, F=letter):
    slots = test_slots(K, D0, T)
    p, r, l, x, y = [i for i, _ in slots]
    return every(slots, [floor0(wordsize(d), w, ap(num(16), p, l)),
                         floor0(v, h, ap(K, ap(K, r, x), y))], F(l, x, y))


def positive16():
    return at(D.zgt, num(15))


def one_word():
    return eq(wordsize(W.O), W.O)


def next_word(d):
    return eq(wordsize(twice(d)), mul(num(16), wordsize(d)))


def prove():
    K, D0, T, d, v, w, r0, x0, l0, y0 = vv(3665, 10)
    Z, O = W.Z, W.O
    B = num(16)
    W0, H0 = bounds(K, D0, T)
    slots = test_slots(K, D0, T)
    p, r, l, x, y = [i for i, _ in slots]
    hs = [LT(Z, K), LT(w, W0), LT(r0, H0), LT(x0, K), LT(l0, B), LT(y0, K)]
    pk, lw, lr, lx, ll, ly = map(hyp, hs)
    h = ap(K, r0, x0)
    w1, h1 = ap(B, w, l0), ap(K, h, y0)
    cut0 = previous('radix_cut')
    _, shift1, last1 = split(law(cut0, B, w, l0, positive16(), ll), 3)
    _, shift2, last2 = split(law(cut0, K, h, y0, pk, ly), 3)

    def f(i, v, w, h):
        return tests(K, D0, T, i, v, w, h)
    old = hyp(f(d, v, w, h))
    after = hyp(f(twice(d), mul(K, v), w1, h1))
    u = ap(B, p, l)
    z = ap(K, ap(K, r, x), y)

    def move(proof, rev):
        i, m, p0, h0 = (d, v, w, h) if rev else (twice(d), mul(K, v), w1, h1)
        a, b = map(hyp, [floor0(wordsize(i), p0, u), floor0(m, h0, z)])
        wa = at(shift1, wordsize(d), u)
        wa = rw(flip(next_word(d)), lambda t: IF(floor0(wordsize(d), w, u), floor0(t, w1, u)), proj(wa, 0)) if rev else rw(flip(next_word(d)), lambda t: IF(floor0(t, w1, u), floor0(wordsize(d), w, u)), proj(wa, 1))
        hb = proj(at(shift2, v, z), 1 - rev)
        result = apply(many(proof, *slots0(slots)), use(wa, a), use(hb, b))
        return intro(proof.f, intro_all(slots, intros([a.f, b.f], result)))
    shift = gens([d, v], pair(move(old, False), move(after, True)))
    first = hyp(f(O, O, w1, h1))
    hit = hyp(letter(l0, x0, y0))
    wf = rw(flip(one_word()), lambda t: floor0(t, w1, w1), proj(last1, 0))
    use0 = apply(many(first, (w, lw), (r0, lr), (l0, ll), (x0, lx), (y0, ly)), wf, proj(last2, 0))
    a, b = map(hyp, [floor0(wordsize(O), w1, u), floor0(O, h1, z)])
    aa = rw(one_word(), lambda t: floor0(t, w1, u), a)
    _, el = split(law(proj(last1, 1), p, l, hyp(LT(l, B)), aa))
    et, ey = split(law(proj(last2, 1), ap(K, r, x), y, hyp(LT(y, K)), b))
    ex, _ = same(K, h, pk, x0, r0, lx, refl(h), x, r, hyp(LT(x, K)), et)
    want = rw(ey, lambda i: letter(l, x, i), rw(ex, lambda i: letter(l, i, y0), rw(el, lambda i: letter(i, x0, y0), hit)))
    check0 = pair(intro(first.f, use0), intro(hit.f, intro_all(slots, intros([a.f, b.f], want))))
    return gens([K, D0, T, w, r0, x0, l0, y0], intros(hs, pair(shift, check0)))


if __name__ == '__main__':
    main(prove)
