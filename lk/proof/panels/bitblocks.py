"""Inject L*H consecutive positions into a dyadic word via H blocks of L bits."""
from bitappend import *
import ranks as Rk


def init(path):
    A.init0(path)
    declare()


def declare():
    global Z, O, h, B, U, m, K, H, b, u, p, w, length, D0, total, params, required, coarse
    Z, O, h, B, U, m, K = A.Z, A.O, A.h, A.B, A.U, A.m, A.K
    Rk.Z, Rk.O = Z, O
    H, b, u, p, w, length, D0, total = vv(2600, 8)
    Rk.h, Rk.B, Rk.U, Rk.m = H, b, u, p
    params = [*A.pars, H, b, u, p, w, length, D0, total]
    coarse = Rk.conditions()
    required = [*T.frame, *coarse, Y.dy(u), LE(length, h), LT(w, K), LT(D0, B), trace(w, length, O, D0),
              LT(Z, length), LE(D0, b), LE(total, mul(length, H))]


def place(t, v):
    a, j, x, r = vv(2610, 4)
    return Bex(a, H, Bex(j, length, Bex(x, suc(u), Bex(r, D0,
           conj(EQ(t, add(mul(length, a), j)), Rk.address(a, x), read(w, j, r), EQ(v, mul(x, r)))))))


def injective():
    a, j, x, r, c, l, y, e, t, t1, v = vv(2620, 11)
    first, second, rest = required[:4], required[4:8], list(map(hyp, required[8:]))
    du, leng, lw, ld, raw, pl, db, room = rest
    frame = apply(at(reuse.copy('ranks'), H, b, u, p), *map(hyp, second))
    pb, ex, one, scale = split(frame, 4)
    small = apply(at(reuse.copy('rankslots'), *A.pars, w, length, D0), *map(hyp, first), leng, lw, ld, raw)
    d0, early, _, different, fine = split(small, 5)

    def positive(addr):
        return proj(proj(addr, 0), 0)

    def distance(a, c, x, y, ac, ch, lx, ly, ax, cy):
        # The coarse step has an existential quotient. Its positivity follows
        # from positivity of the higher address.
        z, g = vv(2632, 2)
        pc = le_lt(pa(5, a), ac)

        def got(z0, eq):
            z = z0
            same = trans(pa(3, z, O), eq)
            zh = use(at(D.pred, z, H), L(flip(same), ch))
            az = D.H(flip(same), ac)
            ay = rw(flip(same), lambda t: Rk.address(t, y), cy)
            mult = apply(many(scale, (z, zh), (a, az), (x, lx), (y, ly)), ax, ay)

            def witness(pr):
                eq0 = trans(pa(11, x, b, g), flip(pr))
                py = proj(positive(cy), 0)
                pg = Y.pos_left(py, trans(pa(12, g, mul(x, b)), eq0))
                return right(trans(pa(12, g, mul(x, b)), eq0), D.factor(pg, mul(x, b)))
            return unpack(mult, g, witness)

        # A predecessor obtained from 1 <= c also handles c = 1.
        return Y.gap_le(O, c, z, use(pa(7, c), pc), got)

    def bound(a, x, r, la, lx, lr, ax):
        def high(ly, top):
            lower = distance(a, H, x, y, la, at(D.gt, H), lx, ly, ax, top)
            xt = D.mul_l(proj(positive(ax), 0), lt_le(lr, db))
            return lt_le(xt, le_le(lower, D.from_succ(y, u, ly)))
        return get(inst(ex, H, at(D.gt, H)), y, high)

    def low(t, lt):
        target = Bex(v, u, AND(Y.dy(v), place(t, v)))

        def digits(lq, lj, eq):
            below = D.under(length, t, pl, a, j, lj, eq)[0]
            la = prove_by_contra(LE(H, a), le_lt(below, lt_le(lt, room)), D.times_l(pl, hyp(LE(H, a))))

            def pair0(lx, ax, lr, rr):
                dr = proj(use(many(early, (j, lj), (r, lt_trans(lr, ld))), rr), 0)
                dy = use(at(use(at(product, x), positive(ax)), r), dr)
                loc = intro_exists(place(t, mul(x, r)), [(a, la), (j, lj), (x, lx), (r, lr)], pack(eq, ax, rr, refl(mul(x, r))))
                return give(target, mul(x, r), bound(a, x, r, la, lx, lr, ax), pair(dy, loc))
            return get(inst(ex, a, lt_trans(la, at(D.gt, H))), x,
                   lambda lx, ax: get(inst(fine, j, lj), r, lambda lr, info: pair0(lx, ax, lr, proj(info, 1))))
        return wrap_ex(at(use(at(D.div, length), pl), t), [a, j], digits)
    product = Y.products()
    available = intro_all([(t, total)], low(t, hyp(LT(t, total))))
    src = hyp(place(t, v))
    dst = hyp(place(t1, v))

    def take(la, lj, lx, lr, first):
        ea, ax, rr, eq = split(first, 4)

        def another(lc, ll, ly, le, second):
            ec, cy, ee, eq1 = split(second, 4)
            end = EQ(t, t1)
            value = trans(flip(eq), eq1)

            def lower(a, c, x, y, r, e, index, ax, cy, lx, ly, lc, lr, ll, le, ee, ac, law):
                ge = distance(a, c, x, y, ac, lt_trans(lc, at(D.gt, H)), lx, ly, ax, cy)
                pe = proj(proj(use(many(early, (index, ll), (e, lt_trans(le, ld))), ee), 0), 0)
                top = right(pa(12, e, y), D.factor(pe, y))
                less = lt_le(D.mul_l(proj(positive(ax), 0), lt_le(lr, db)), le_le(ge, top))
                return reject(L(law, less), end)

            def same(ac):
                ax1 = rw(ac, lambda k: Rk.address(k, x), ax)
                xy = apply(many(one, (c, lt_trans(lc, at(D.gt, H))), (x, lx), (y, ly)), ax1, cy)
                expr = trans(value, lift(flip(xy), lambda f: mul(f, e)))
                px = proj(positive(ax), 0)
                re = D.anti(cancel_times(px, same_le(expr)), cancel_times(px, same_le(flip(expr))))
                ej = rw(re, lambda z: read(w, j, z), rr)
                jl = apply(many(different, (j, lj), (l, ll), (e, lt_trans(le, ld))), ej, ee)
                return combine(ea, lift(ac, lambda b: add(mul(length, b), j)), lift(jl, lambda d: add(mul(length, c), d)), flip(ec))
            return tri(a, c, lambda q: lower(a, c, x, y, r, e, l, ax, cy, lx, ly, lc, lr, ll, le, ee, q, value),
                   same, lambda q: lower(c, a, y, x, e, r, j, cy, ax, ly, lx, la, le, lj, lr, rr, q, flip(value)))
        return wrap_ex(dst, [c, l, y, e], another)
    single = intro_all([(t, total), (t1, total), (v, u)], intros([src.f, dst.f], wrap_ex(src, [a, j, x, r], take)))
    return gens(params, intros(required, pair(available, single)))


if __name__ == '__main__':
    init(sys.argv[1])
    W.finish(injective())
