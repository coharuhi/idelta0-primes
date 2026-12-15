"""One word evaluated on a small state. Both directions of the letter recursion."""
from lettertape import *
from state_digit import residue, last_digit, same_remainder


def evaluate(K, D0, T, d, w, s, t, F=letter):
    h = V(3690)
    return Bex(h, mul(K, T), AND(tape(K, D0, T, d, w, h, s, F), residue(K, h, t)))


def step_test(K, D0, T, d, w, s, l, y, F=letter):
    x = V(3691)
    return Bex(x, K, AND(evaluate(K, D0, T, d, w, s, x, F), F(l, x, y)))


def prove():
    K, D0, T, d, w, s, l, y, h, r, x, g = vv(3692, 12)
    Z, O = W.Z, W.O
    B = num(16)
    W0, H0 = bounds(K, D0, T)
    fs = frame(K, D0, T)
    frame0 = list(map(hyp, fs))
    high, dk, dn, unit, total, one, grow = frame0
    pk = proj(dk, 0)
    l1 = point1(unit, total, one, dn)
    ps = last_le(l1)
    ls = hyp(LT(s, K))
    ly = hyp(LT(y, K))

    def run(i, w, t):
        return evaluate(K, D0, T, i, w, s, t)
    # At width 1 the whole trace is just the original state.
    i, v = vv(3675, 2)
    li, di, pt = map(hyp, [LT(i, suc(O)), dy(i), place(K, i, v)])
    ei = D.anti(last_le(li), use(pa(7, i), proj(di, 0)))
    ev = law(one, O, v, O, rw(ei, lambda n: place(K, n, v), pt), unit)
    block = pair(left(flip(Y.one_l(s)), pa(15, s)), H(flip(Y.one_l(suc(s))), max0(s)))
    here = intro(EQ(i, O), rw(flip(ev), lambda n: floor0(n, s, s), block))
    impossible = absurd(hyp(LT(i, O)), use(pa(7, i), proj(di, 0)), tests(K, D0, T, i, v, w, s))
    valid = intro_all([(i, suc(O)), (v, suc(T))], intros([di.f, pt.f], pair(here, intro(LT(i, O), impossible))))
    bound = lt_le(ls, left(pa(10, K), P.scale(K, ps)))
    zero = eq(s, ap(K, Z, s))
    seed = give(residue(K, s, s), Z, at(D.zgt, s), zero)
    initial = give(run(O, w, s), s, bound, pair(valid, seed))

    def read(_, data):
        f, r0 = split(data)
        point = at_index(f, O, O, Y.dy_one(), max0(O), l1, unit)
        lo, hi = split(use(proj(point, 0), refl(O)))
        e = D.anti(last_le(H(Y.one_l(suc(s)), hi)), left(Y.one_l(s), lo))
        return same_remainder(K, pk, s, y, s, ly, ls, rw(e, lambda u: residue(K, u, y), r0), seed)
    identity = gens([w, s], intro(ls.f, pair(initial, gen(y, intros([ly.f, run(O, w, y)], get(hyp(run(O, w, y)), h, read))))))
    ext = law(previous('lettertape'), K, D0, T, *frame0)
    hs = [LT(d, D0), dy(d), LT(w, W0), ls.f, LT(l, B), ly.f]
    ld, dd, lw, _, ll, _ = map(hyp, hs)
    dest = run(twice(d), ap(B, w, l), y)
    src = step_test(K, D0, T, d, w, s, l, y)

    def forward(lx, data):
        old, hit = split(data)

        def take(lh, body):
            valid, rem = split(body)

            def unpack0(lr, e):
                old0 = rw(e, lambda u: tape(K, D0, T, d, w, u, s), valid)
                rule = law(ext, d, w, r, x, s, l, y, ld, dd, lw, le_lt(last_le(lr), lh), lx, ll, ly)
                value = use(use(proj(rule, 0), old0), hit)
                valid1 = rw(flip(e), lambda u: tape(K, D0, T, twice(d), ap(B, w, l), ap(K, u, y), s), value)

                def choose(lv, pos):
                    point = at_index(valid, d, v, dd, max0(d), lv, pos)
                    final = proj(use(proj(point, 0), refl(d)), 1)
                    # h < v*(s+1) <= K*v <= T.
                    bound = right(pa(12, v, K), P.scale(v, D.discard(s, K, ls)))
                    low = lt_le(final, le_le(bound, proj(law(grow, d, v, ld, dd, pos), 0)))
                    fit = lt_le(D.under(K, ap(K, h, y), pk, h, y, ly, refl(ap(K, h, y)))[1], P.scale(K, D.discard(h, T, low)))
                    return give(dest, ap(K, h, y), fit, pair(valid1, last_digit(K, pk, h, y, ly)))
                return get(use(inst(total, d, lt_trans(ld, max0(D0))), dd), v, choose)
            return get(rem, r, unpack0)
        return get(old, h, take)

    def backward(lh, data):
        valid, rem = split(data)

        def drop(lg, e):
            lg0 = le_lt(last_le(lg), lh)

            def read0(lr, lx, f):
                hit = trans(e, lift(f, lambda u: ap(K, u, y)))
                next0 = rw(hit, lambda z: tape(K, D0, T, twice(d), ap(B, w, l), z, s), valid)
                rule = law(ext, d, w, r, x, s, l, y, ld, dd, lw, lr, lx, ll, ly)
                prior, edge = split(use(proj(rule, 1), next0))
                prior0 = rw(flip(f), lambda z: tape(K, D0, T, d, w, z, s), prior)
                digit = rw(flip(f), lambda z: residue(K, z, x), last_digit(K, pk, r, x, lx))
                return give(src, x, lx, pair(give(run(d, w, x), g, lg0, pair(prior0, digit)), edge))
            return divide0(pk, g, lg0, r, x, read0)
        return get(rem, g, drop)
    step = gens([d, w, s, l, y], intros(hs, equiv(src, dest, get(hyp(src), x, forward), get(hyp(dest), h, backward))))
    return gens([K, D0, T], intros(fs, pair(identity, step)))


if __name__ == '__main__':
    main(prove)
