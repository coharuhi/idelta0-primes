"""From numerical positions to the three packed-array lemmas. No arrays as primitives."""
import write as W
from write import *
from arithmetic import pa, add_lt, lt_trans, tri
import blocks as bl
import digits as D
from digits import (LE, lift, combine, add_l, plus_l, le_lt, lt_le, from_succ,
                    left, right, L, H, mul_l, times_l, make_digit, from_rem, under)


def swap(a, b, c):
    # (a+b)+c = (a+c)+b
    return combine(pa(2, a, b, c), lift(pa(3, b, c), lambda x: add(a, x)), flip(pa(2, a, c, b)))


def period():
    u, n, r, t, q = [V(i) for i in range(102, 107)]
    pu, old = hyp(LT(Z, u)), hyp(bl.slot(n, u, r))
    offset = mul(u, mul(B, t))

    def go(_, p):
        lo, hi = split(p)
        mq, mt = mul(B, q), mul(B, t)
        a = add(mq, r)
        change = trans(lift(pa(14, B, q, t), lambda s: add(s, r)), swap(mq, mt, r))
        more = trans(lift(change, suc), swap(a, mt, O))
        low = trans(lift(change, lambda v: mul(u, v)), pa(14, u, a, mt))
        high = trans(lift(more, lambda v: mul(u, v)), pa(14, u, suc(a), mt))
        l = left(flip(low), D.add_r(lo, offset))
        v = H(flip(high), add_lt(hi, offset))
        return make_digit(add(n, offset), u, r, add(q, t), pu, l, v)
    return gens([u, n, r, t], intros([pu.f, old.f], get(old, q, go)))


def offset(u, v, e, y):
    # v=u*(B*t) gives u*(B*(t*y))=v*y.
    t = W.expr[W.expr[D.data(e)[1]][2]][2]
    return combine(lift(flip(pa(11, B, t, y)), lambda s: mul(u, s)),
                   flip(pa(11, u, mul(B, t), y)), lift(flip(e), lambda s: mul(s, y)))


def preserve():
    # A write at v preserves any digit at u for which u*B divides v.
    u, v, t, n, q, r, y, c, s = [V(i) for i in range(107, 116)]
    p = add(mul(v, y), r)
    pu, divides, old, lc, eqn = map(hyp, [LT(Z, u), EQ(v, mul(u, mul(B, t))), bl.slot(n, u, c),
                                  LT(c, B), EQ(n, add(mul(v, q), r))])
    common = add(n, mul(u, mul(B, mul(t, y))))
    old1 = apply(at(shift, u, n, c, mul(t, y)), pu, old)
    vy, vq = mul(v, y), mul(v, q)
    # n + u(B(ty)) = (vy+r) + u(B(tq)).
    eqc = combine(lift(offset(u, v, divides, y), lambda x: add(n, x)),
                lift(eqn, lambda x: add(x, vy)), swap(vq, r, vy),
                lift(pa(3, vq, vy), lambda x: add(x, r)), swap(vy, vq, r),
                lift(flip(offset(u, v, divides, q)), lambda x: add(p, x)))

    def alter(ls, digit):
        new1 = apply(at(shift, u, p, s, mul(t, q)), pu, digit)
        new2 = rw(flip(eqc), lambda x: bl.slot(x, u, s), new1)
        same = apply(at(D.du, u, common, s, c), pu, ls, lc, new2, old1)
        return rw(same, lambda x: bl.slot(p, u, x), digit)
    result = get(use(at(D.de, u, p), pu), s, alter)
    return gens([u, v, t, n, q, r, y, c], intros([pu.f, divides.f, old.f, lc.f, eqn.f], result))


def conditions():
    # All hypotheses are ordinary arithmetic formulas.
    i, j, u, v, w = [V(k) for k in range(51, 56)]
    addr = bl.address
    exist = Ball(i, suc(h), Bex(u, suc(U), addr(i, u)))
    uniq = Ball(i, suc(h), Ball(u, suc(U), Ball(v, suc(U), chain(addr(i, u), addr(i, v), EQ(u, v)))))
    sep = Ball(i, h, Ball(j, suc(i), Ball(u, suc(U), Ball(v, suc(U),
        chain(addr(j, u), addr(suc(i), v), E(w, EQ(v, mul(u, mul(B, w)))))))))
    return [LT(Z, B), exist, uniq, sep]


def positive(addr):
    p = addr
    for _ in range(3):
        p = proj(p, 0)
    return p


def valid_code(v, vu, y, ly, r, lr):
    # v*y+r < B*U, with v<=U and r<v.
    n = add(mul(v, y), r)
    hi = H(flip(D.succmul(v, y)), add_l(mul(v, y), lr))
    # v>0 by 0<=r<v.
    pv = le_lt(pa(5, r), lr)
    half = lt_le(hi, times_l(pv, D.discard(y, B, ly)))
    return lt_le(H(pa(12, v, B), half), times_l(D.pb, from_succ(v, U, vu)))


def start_proof():
    x = bl.x
    l = hyp(LT(x, B))
    u = V(116)

    def first(lu, a):
        pu = positive(a)
        n = mul(u, x)
        ok = valid_code(u, lu, x, l, Z, pu)
        bound = L(pa(1, n), ok)
        slot = from_rem(n, u, x, pu, pu, flip(pa(1, n)))
        return bl.intro_exists(Bex(bl.z, K, bl.read(bl.z, Z, x)), [(n, bound), (u, lu)], pair(a, slot))
    return gen(x, intro(l.f, get(inst(exist, Z, at(D.zgt, h)), u, first)))


def uniqueness_proof():
    z, i, x, y = bl.z, bl.i, bl.x, bl.y
    u, v = V(117), V(118)
    lz, li, lx, ly, rx, ry = map(hyp, [LT(z, K), LT(i, suc(h)), LT(x, B), LT(y, B), bl.read(z, i, x), bl.read(z, i, y)])

    def go(lu, au, lv, av):
        a, b = split(au)
        c, d = split(av)
        equal = apply(inst(inst(inst(uniq, i, li), u, lu), v, lv), a, c)
        digit = rw(flip(equal), lambda t: bl.slot(z, t, y), d)
        return apply(at(D.du, u, z, x, y), positive(a), lx, ly, b, digit)
    ans = get(rx, u, lambda lu, au: get(ry, v, lambda lv, av: go(lu, au, lv, av)))
    return gen(z, intro(lz.f, gen(i, intro(li.f, gen(x, intro(lx.f, gen(y, intros([ly.f, rx.f, ry.f], ans))))))))


def write_proof():
    i, z, y = bl.i, bl.z, bl.y
    j, c = V(17), V(18)
    li, lz, ly = map(hyp, [LT(i, h), LT(z, K), LT(y, B)])
    u, v, t, q, r = [V(k) for k in range(119, 124)]

    def place(lv, av):
        pv = positive(av)

        def quotient(lr, e):
            new = add(mul(v, y), r)
            bound = valid_code(v, lv, y, ly, r, lr)
            slot = from_rem(new, v, y, pv, lr, refl(new))
            after = give(bl.read(new, suc(i), y), v, lv, pair(av, slot))
            lj, lc, old = map(hyp, [LT(j, suc(i)), LT(c, B), bl.read(z, j, c)])

            def previous(lu, au):
                a, oldslot = split(au)
                divs = apply(inst(inst(inst(inst(sep, i, li), j, lj), u, lu), v, lv), a, av)

                def keep(divides):
                    ans = apply(at(stable, u, v, t, z, q, r, y, c), positive(a), divides, oldslot, lc, e)
                    return give(bl.read(new, j, c), u, lu, pair(a, ans))
                return unpack(divs, t, keep)
            prefix = gen(j, intro(lj.f, gen(c, intros([lc.f, old.f], get(old, u, previous)))))
            rest = Ball(j, suc(i), Ball(c, B, IF(bl.read(z, j, c), bl.read(bl.q, j, c))))
            target = Bex(bl.q, K, AND(bl.read(bl.q, suc(i), y), rest))
            return give(target, new, bound, pair(after, prefix))
        return get(at(use(at(D.div, v), pv), z), q, lambda _, f: get(f, r, quotient))
    ans = get(inst(exist, suc(i), add_lt(li, O)), v, place)
    return gen(i, intro(li.f, gen(z, intro(lz.f, gen(y, intro(ly.f, ans))))))


def prove():
    global h, B, U, VV, K, Z, O, exist, uniq, sep, shift, stable
    h, B, U, VV, K, Z, O = bl.h, bl.B, bl.U, bl.VV, bl.K, W.Z, W.O
    D.setup()
    _, exist, uniq, sep = map(hyp, conditions())
    shift = period()
    stable = preserve()
    ini, upd, det = start_proof(), write_proof(), uniqueness_proof()
    assert [ini.f, upd.f, det.f] == [bl.start(), bl.update(), bl.single()]
    return ini, upd, det
