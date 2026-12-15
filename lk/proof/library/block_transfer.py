"""Transfer a complete aligned tree. Agreement is needed only for legal nonempty blocks."""
from top_blocks import *


def from_block(t, k, v):
    return tagged(331, [t, k], v)


def to_block(t, k, v):
    return tagged(332, [t, k], v)


def to_flag(k):
    return tagged(333, [k], W.Z)


def matches(u, s, src, dst):
    t, k, v = vv(1310, 3)
    return every([(t, suc(u)), (k, u), (v, suc(s))], [dy(t), LE(mul(t, suc(k)), u)], iff(src(t, k, v), dst(t, k, v)))


def transfer(given, nodes, leaves, u, s, f, src, dst, F, G):
    a, b, c, d = split(given, 4)
    t, k, v, w, x, y = vv(1310, 6)
    cap = suc(s)
    idx = [(t, suc(u)), (k, u)]
    lt, lk, lv, lw, lx, ly, dt, fit = map(hyp, [LT(t, suc(u)), LT(k, u), *[LT(a, cap) for a in [v, w, x, y]], dy(t), LE(mul(t, suc(k)), u)])
    pt = proj(dt, 0)

    def forward(y, p):
        eq0 = law(nodes, t, lt, k, lk, v, y, dt, fit)
        return give(Bex(v, cap, dst(t, k, v)), v, y, use(proj(eq0, 0), p))
    have = intro_all(idx, intros([dt.f, fit.f], get(law(a, t, lt, k, lk, dt, fit), v, forward)))

    def to_old(t, k, v, lv, dt, room):
        pos = proj(dt, 0)
        lt = under(le_le(setup_normal()[2](t, mul(t, suc(k)), pa(5, mul(t, k))), room))
        lk = lt_le(at(D.gt, k), le_le(D.factor(pos, suc(k)), room))
        return use(proj(law(nodes, t, lt, k, lk, v, lv, dt, room), 1), hyp(dst(t, k, v)))
    old = law(b, t, lt, k, lk, v, lv, w, lw, dt, fit, to_old(t, k, v, lv, dt, fit), to_old(t, k, w, lw, dt, fit))
    one = intro_all([*idx, *ran([v, w], cap)], intros([dt.f, fit.f, dst(t, k, v), dst(t, k, w)], old))
    big = twice(t)
    h = hyp(LE(mul(big, suc(k)), u))
    l, r = twice(k), suc(twice(k))
    rfit = setup_normal()[1](h, mul(t, suc(r)), u)
    lfit = le_le(D.times_l(pt, weak_lt(at(D.gt, r))), rfit)
    law0 = law(c, t, lt, k, lk, v, lv, x, lx, y, ly, dt, h, to_old(big, k, v, lv, dbl(t, dt), h),
             to_old(t, l, x, lx, dt, lfit), to_old(t, r, y, ly, dt, rfit))
    avg = intro_all([*idx, *ran([v, x, y], cap)], intros([dt.f, h.f, dst(big, k, v), dst(t, l, x), dst(t, r, y)], law0))
    fit0 = left(flip(Y.one_l(suc(k))), D.discard(k, u, lk))
    old0 = law(d, k, lk, v, lv, to_old(W.O, k, v, lv, Y.dy_one(), fit0))
    conn = inst(leaves, k, lk)
    yes = use(proj(old0, 0), use(proj(conn, 1), hyp(G(k))))
    no = use(proj(old0, 1), prove_by_contra(F(k), use(proj(conn, 0), hyp(F(k))), hyp(-G(k))))
    first = intro_all([(k, u), (v, cap)], intro(dst(W.O, k, v), pair(intro(G(k), yes), intro(-G(k), no))))
    out = pack(have, one, avg, first)
    assert out.f == block_formula(dst, u, s, f, G)
    return out


def prove():
    u, s, f = fs = vv(845, 3)
    k = V(1311)
    hs = [block_formula(from_block, u, s, f, flag), matches(u, s, from_block, to_block), Ball(k, u, iff(flag(k), to_flag(k)))]
    out = transfer(*map(hyp, hs), *fs, from_block, to_block, flag, to_flag)
    return gens(fs, intros(hs, out))


if __name__ == '__main__':
    run(prove)
