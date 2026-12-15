"""Both the list and the mixed-radix encoding are total injective slot maps."""
from bitappend import *
import bitblocks as BB, ranks as RK, product as PP


def laws(length, limit, slot, total, one, distinct):
    k, l, i, j = vv(3055, 4)
    lk, ll, li, lj = [hyp(LT(a, b)) for a, b in [(k, length), (l, length), (i, limit), (j, limit)]]
    first = get(inst(total, k, lk), i, lambda li, g: give(Bex(i, limit, AND(Y.dy(i), slot(k, i))), i, li, g))
    supply = intro_all([(k, length)], first)
    same = one(k, i, j, lk, li, lj)
    unique = intro_all([(k, length), (i, limit), (j, limit)], intros([slot(k, i), slot(k, j)], same))
    diff = distinct(k, l, i, lk, ll, li)
    inject = intro_all([(k, length), (l, length), (i, limit)], intros([slot(k, i), slot(l, i)], diff))
    return pack(supply, unique, inject)


def tape():
    w, J, d = vv(2580, 3)
    frame = [*T.frame, LE(J, A.h), LT(w, A.K), LT(d, A.B), trace(w, J, W.O, d)]
    jh, lw, ld, _ = map(hyp, frame[4:])
    src = apply(at(reuse.copy('rankslots'), *A.pars, w, J, d), *map(hyp, frame))
    dy, _, _, apart, total = split(src, 5)

    def slot(k, i):
        return read(w, k, i)

    def same(k, i, j, lk, li, lj):
        return apply(many(T.single, (w, lw), (k, lt_trans(lt_le(lk, jh), at(D.gt, A.h))), (i, lt_trans(li, ld)), (j, lt_trans(lj, ld))),
                  hyp(slot(k, i)), hyp(slot(k, j)))

    def diff(k, l, i, lk, ll, li):
        return apply(many(apart, (k, lk), (l, ll), (i, lt_trans(li, ld))), hyp(slot(k, i)), hyp(slot(l, i)))
    return gens([w, J, d], intros(frame, pair(dy, laws(J, d, slot, total, same, diff))))


def mixed():
    H, b, u, p, w, length, D0, total = BB.params[4:]
    base = list(map(hyp, BB.required))
    _, le, lw, ld, raw, pl, _, _ = base[8:]
    available, apart = split(apply(at(reuse.copy('bitblocks'), *BB.params), *base))
    one = split(apply(at(reuse.copy('ranks'), H, b, u, p), *base[4:8]), 4)[2]

    def same(k, i, j, lk, li, lj):
        a, t, x, r, c, f, y, g = vv(3091, 8)

        def first(la, lt, lx, lr, data):
            ea, ax, read0, eq0 = split(data, 4)

            def second(lc, lf, ly, lg, more):
                ec, cy, read1, eq1 = split(more, 4)

                def coord(a, t, la, lt, eq):
                    return PP.Parts(k, length, pl, (t, a), (lt, la), eq)
                et, el = coord(a, t, la, lt, ea).same(coord(c, f, lc, lf, ec))
                pos = rw(flip(el), lambda v: RK.address(v, y), cy)
                rx = apply(many(one, (a, lt_trans(la, at(D.gt, H))), (x, lx), (y, ly)), ax, pos)
                loc = rw(flip(et), lambda v: read(w, v, g), read1)
                lg0 = lt_trans(lg, ld)
                rg = apply(many(T.single, (w, lw), (t, lt_trans(lt_le(lt, le), at(D.gt, A.h))), (r, lt_trans(lr, ld)), (g, lg0)), read0, loc)
                return combine(eq0, lift(rx, lambda v: mul(v, r)), lift(rg, lambda v: mul(y, v)), flip(eq1))
            return wrap_ex(hyp(BB.place(k, j)), [c, f, y, g], second)
        return wrap_ex(hyp(BB.place(k, i)), [a, t, x, r], first)

    def diff(k, l, i, lk, ll, li):
        return apply(many(apart, (k, lk), (l, ll), (i, li)), hyp(BB.place(k, i)), hyp(BB.place(l, i)))
    return gens(BB.params[4:], intros(BB.required, laws(total, u, BB.place, available, same, diff)))


if __name__ == '__main__':
    BB.init(sys.argv[1])
    W.finish(gens(A.pars, pair(tape(), mixed())))
