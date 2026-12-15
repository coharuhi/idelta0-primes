"""The recorded doubling trace to t occupies at least the binary length of any q<=t."""
from source175 import *
from number_masks import numbering
from index_order import position
from index_product import next_pos


def prove():
    fs = vv(930, 4)
    lo = vv(934, 7)
    n, A0, q, i = vv(941, 4)
    H0, rad, u, pred, small, ell, t = lo
    r, d, a, b = vv(945, 4)
    base = phys(*fs)
    h, B, U, m = base

    def pos(k, x):
        return position(A0, k, x)

    def digit(j, x):
        return pick(base, small, j, x)
    hs = [*rank_frame(*fs), *mixed_frame(fs, lo), LT(W.Z, A0), *numbering(n, A0), LE(q, n), pos(i, q), LE(q, t)]
    given = list(map(hyp, hs))
    frame0 = given[:4]
    _, _, _, _, _, length, lw, lt, trace, _, _ = given[4:15]
    pa0, unit, total, once, step, wide, known, lower = given[15:]
    past, mid, final = split(trace, 3)
    order = proj(law(previous('index_order'), n, A0, pa0, unit, total, once, step), 1)
    square = previous('square')
    for _ in range(20):
        frame0 = split(law(square, *fs, *frame0), 4)
        fs = mul_frame(fs)
    one = split(law(previous('tape'), *base, *frame0), 4)[2]
    li = split(known, 3)[1]
    pq = proj(proj(known, 0), 0)
    p1 = use(pa(7, q), pq)
    wrong = hyp(LT(ell, i))

    def smaller(k, x, pk, le, spec):
        lt0 = le_lt(le, wrong)
        return use(proj(law(order, x, under(pk), q, under(wide), k, split(spec, 3)[1], i, li, spec, known), 1), lt0)

    def hit(r):
        return Bex(d, B, conj(LE(d, n), pos(r, d), digit(r, d)))

    def claim(r):
        return IF(LE(r, ell), hit(r))
    unit0 = pack(Y.dy_one(), pa0, unit)
    start = intro(LE(W.Z, ell), give(hit(W.Z), W.O, le_lt(le_le(p1, lower), lt), pack(le_le(p1, wide), unit0, past)))
    now = hyp(LE(suc(r), ell))
    earlier = lt_le(at(D.gt, r), now)

    def same(k, lk, x, lx, y, ly, p, f):
        return law(one, small, lw, k, under(le_le(lk, length)), x, lx, y, ly, p, f)

    def from_d(ld, info):
        dn, ps, read0 = split(info, 3)
        low = lt_le(smaller(r, d, dn, weak_lt(earlier), ps), wide)
        nxt = next_pos(step, d, r, A0, low, ps)

        def advance(la, lb, g):
            p0, p1, link = split(g, 3)
            eq0 = same(r, weak_lt(earlier), a, la, d, ld, p0, read0)
            move = trans(link, lift(eq0, twice))
            bounded = spacing(d, q, proj(ps, 0), proj(known, 0),
                     smaller(r, d, dn, weak_lt(earlier), ps))
            le = left(flip(move), le_le(bounded, wide))
            top = rw(flip(move), lambda v: pos(suc(r), v), nxt)
            return give(hit(suc(r)), b, lb, pack(le, top, p1))
        return wrap_ex(inst(mid, r, earlier), [a, b], advance)
    step0 = intro(now.f, get(use(hyp(claim(r)), weak_lt(earlier)), d, from_d))
    finish = law(induction(r, claim(r), start, step0), ell, pa(15, ell))

    def stop(ld, g):
        dn, ps, loc = split(g, 3)
        clash = smaller(ell, d, dn, pa(15, ell), ps)
        equal = same(ell, pa(15, ell), d, ld, t, lt, loc, final)
        return L(equal, clash)
    enough = prove_by_contra(wrong.f, get(finish, d, stop), lower)
    return gens([*vv(930, 4), *lo, n, A0, q, i], intros(hs, enough))


def mul_frame(frame):
    h, b, u, r = frame
    return [h, mul(b, b), mul(u, u), add(mul(b, r), r)]


if __name__ == '__main__':
    run(prove)
