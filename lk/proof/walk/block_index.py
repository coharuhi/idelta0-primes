"""Write d=v*e with v a marked D-power and e<D. Its index is H*i+j, where D=2^H."""
from short_index import *


def nested(fields, f):
    for x, b in reversed(fields):
        f = Bex(x, b, f)
    return f


def witness(f, *args):
    if len(args) == 1:
        return args[0]
    t, b, *more = args
    _, var, body = W.expr[f]
    content = -W.expr[-body][2]
    return give(f, t, b, witness(W.sub(content, var, t), *more))


def location(K, n, D0, m, T, H, d, k):
    v, e, i, j = vv(2121, 4)
    return nested([(v, suc(d)), (e, D0), (i, suc(k)), (j, suc(k))],
        conj(dy(e), EQ(mul(v, e), d), rank(D0, m, i, v), local_index(K, n, T, e, j), EQ(k, add(mul(H, i), j))))


def block_hs(K, n, D0, m, T, H):
    return [EQ(K, suc(n)), LE(D0, n), *frame(K, D0, T), LT(W.Z, m), EQ(D0, suc(m)), LT(H, D0), local_index(K, n, T, D0, H)]


def prove(gaps, ranks, small):
    K, n, D0, m, T, H, d, k, r = vv(2125, 9)
    v, e, i, j, u, f, a, b = vv(2134, 8)
    Z, O = W.Z, W.O
    hs = block_hs(K, n, D0, m, T, H)
    *fields, pm, base, lh, height = map(hyp, hs)
    dd = fields[4]
    fit = fields[1]
    mn = le_le(right(flip(base), weak_lt(at(D.gt, m))), fit)
    wide = H0(flip(base), L(Y.zero_l(O), add_lt(pm, O)))
    first, step = split(law(ranks, D0, m, pm, base, dd))
    unit, advance, same0, _ = split(law(small, K, n, D0, T, *fields), 4)
    separation = law(gaps, D0, m, pm, base)

    def loc(d, k):
        return location(K, n, D0, m, T, H, d, k)
    begin = witness(loc(O, Z), O, at(D.gt, O), O, wide, Z, at(D.gt, Z), Z, at(D.gt, Z), pack(Y.dy_one(), pa(10, O), first, unit, eq(Z, add(mul(H, Z), Z))))
    given = hyp(loc(d, k))
    ok = hyp(LT(suc(k), m))

    def next0(lv, le, li, lj, body):
        de, hit, tag, idx, total = split(body, 5)
        goal = loc(twice(d), suc(k))

        def keep(short):
            now = law(advance, e, j, le, de, idx)
            updated = trans(pa(14, v, e, e), lift(hit, twice))
            val = trans(lift(total, suc), pa(2, mul(H, i), j, O))
            return witness(goal, v, under(le_le(last_le(lv), D.in_sum(d, d))), twice(e), short,
                      i, lt_trans(li, at(D.gt, suc(k))), suc(j), add_lt(lj, O), pack(dbl(e, de), updated, tag, now, val))

        def carry(edge):
            here = rw(edge, lambda w: local_index(K, n, T, w, suc(j)), law(advance, e, j, le, de, idx))
            match = law(same0, D0, suc(j), H, lt_le(le_lt(D.discard(j, suc(k), lj), ok), mn), lt_le(lh, fit), here, height)
            value = combine(lift(total, suc), pa(2, mul(H, i), j, O), lift(match, lambda t: add(mul(H, i), t)),
                         eq(add(mul(H, i), H), add(mul(H, suc(i)), Z)))
            changed = combine(pa(12, D0, v), lift(flip(edge), lambda t: mul(v, t)), pa(14, v, e, e), lift(hit, twice))
            out = trans(pa(10, mul(D0, v)), changed)
            return witness(goal, mul(D0, v), under(same_le(changed)), O, wide, suc(i), add_lt(li, O), Z, at(D.zgt, suc(k)),
                        pack(Y.dy_one(), out, law(step, i, v, tag), unit, value))
        return with_le(spacing(e, D0, de, dd, le), keep, carry)
    grow = gens([d, k], intros([ok.f, given.f], wrap_ex(given, [v, e, i, j], next0)))
    other = hyp(loc(d, r))
    lk, lr = map(hyp, [LT(k, m), LT(r, m)])

    def compare(lv, le, li, lj, s, lu, lf, la, lb, t):
        de, hit, tag, idx, total = split(s, 5)
        df, match, tag0, idx0, total0 = split(t, 5)
        pv, pu = proj(proj(tag, 0), 0), proj(proj(tag0, 0), 0)

        def bound(v, pv, le, hit):
            return H0(pa(12, v, D0), L(hit, D.mul_l(pv, le)))

        def clash(i, a, v, u, sv, su, top, under0):
            lt = hyp(LT(v, u))
            large = use(proj(law(separation, i, a, v, u, sv, su), 1), lt)
            return prove_by_contra(lt.f, top, le_le(large, last_le(under0)))
        lo = clash(i, a, v, u, tag, tag0, bound(v, pv, le, hit), lu)
        hi = clash(a, i, u, v, tag0, tag, bound(u, pu, lf, match), lv)
        vu = D.anti(hi, lo)
        ef = cancel_product(pv, combine(hit, flip(match), lift(flip(vu), lambda t: mul(t, f))))

        def low(l, t):
            return le_lt(last_le(l), t)
        ia = law(proj(law(separation, i, a, v, u, tag, tag0), 0), vu, low(li, lk), low(la, lr))
        jb = law(same0, e, j, b, lt_le(low(lj, lk), mn), lt_le(low(lb, lr), mn), idx,
                 rw(flip(ef), lambda w: local_index(K, n, T, w, b), idx0))
        return combine(total, lift(ia, lambda t: add(mul(H, t), j)), lift(jb, lambda t: add(mul(H, a), t)), flip(total0))
    same1 = wrap_ex(given, [v, e, i, j], lambda *ps: wrap_ex(other, [u, f, a, b], lambda *qs: compare(*ps, *qs)))
    single = gens([d, k, r], intros([lk.f, lr.f, given.f, other.f], same1))
    return gens([K, n, D0, m, T, H], intros(hs, pack(begin, grow, single)))
H0 = H


if __name__ == '__main__':
    certify(prove)
