"""A numerical bit budget implies the tape certificate, without exponentiation totality."""
from log_exists import *
from index_order import position
import inst as expand


class Restricted:
    def __init__(self, src, limit0, le):
        self.A, self.index = src.A, src.index
        first, *rest = src.rules()
        self.fields = [first, *restrict(limit0, src.X, src.A, src.index, pack(*rest), le)]

    def rules(self):
        return self.fields


def common_index(A, B):
    d, k, j = vv(1370, 3)
    hs = [LE(d, A.X), LE(d, B.X), dy(d), LT(k, A.A), LT(j, B.A), A.index(k, d), B.index(j, d)]
    left0, right0, dd, lk, lj, ak, bj = map(hyp, hs)
    compare = agreement(d, Restricted(A, d, left0), Restricted(B, d, right0))
    same = proj(law(compare, d, dd, pa(15, d), k, lk, j, lj, ak, bj), 0)
    return gens([d, k, j], intros(hs, same))


def packet(X, M, h, B, t):
    z = V(282)
    return conj(LT(h, t), EQ(B, suc(t)), dy(B), Bex(z, suc(X), rank(B, t, h, z)), LE(M, B))


def quality(X, M, h):
    B, t = vv(1375, 2)
    return nested([(B, suc(X)), (t, B)], packet(X, M, h, B, t))


def prove():
    X, M, e, f, h, D0, d, i, j, t = vv(1380, 10)
    Z, O = W.Z, W.O
    A, C = Chart(X, 1390), Chart(M, 1394)
    hs = [log_graph(X, e), log_graph(M, f), LT(Z, h), LT(h, M), LE(mul(suc(f), h), e)]
    xlog, mlog, ph, small, cost = map(hyp, hs)
    room = expand.copy('radix_room', A.index)
    order = expand.copy('index_order', C.index)
    compare = common_index(A, C)
    fe = lt_le(at(D.gt, f), le_le(right(pa(12, h, suc(f)), D.factor(ph, suc(f))), cost))

    def from_X(lD, dD, tall, ga, le, xhit):
        def from_M(ld, dd, above, gb, lf, mhit):
            ag, bg = split(ga, 5), split(gb, 5)
            top = pack(dD, le, xhit)
            low = pack(dd, lf, mhit)
            # If D0<=d then the chart for M reads e at D0 as well.
            # Its order property contradicts f<e.
            dX = last_le(lD)
            dm = last_le(ld)
            larger = hyp(LE(D0, d))
            inM = le_le(larger, dm)
            order0 = proj(law(order, M, C.A, *bg), 1)

            def contradiction(lj, cj):
                same = law(compare, D0, e, j, dX, inM, dD, le, lj, xhit, cj)
                wrong = law(order0, d, ld, D0, under(inM), f, lf, j, lj, low, pack(dD, lj, cj))
                return use(proj(wrong, 1), H(same, fe))
            fail = get(law(bg[2], D0, under(inM), dD), j, contradiction)
            less = prove_by_contra(larger.f, fail, larger)
            B = twice(d)
            bound = le_le(spacing(d, D0, dd, dD, less), dX)
            lt = lt_le(less, dX)

            def known(li, xi):
                same = law(compare, d, i, f, weak_lt(lt), dm, dd, li, lf, xi, mhit)
                return rw(same, lambda a: position(A.A, a, d, A.index), pack(dd, li, xi))
            ready = get(law(ag[2], d, lt_trans(lt, at(D.gt, X)), dd), i, known)
            _, l0, x0 = split(ready, 3)
            l1, x1 = split(law(ag[-1], d, lt, f, l0, dd, x0))
            db = dbl(d, dd)
            base = pack(db, l1, x1)

            def build(t, eqt, lt0):
                fit = last_le(H(eqt, above))
                ht = lt_le(small, fit)
                pt = lt_trans(ph, ht)
                mask = law(room, X, A.A, D0, e, B, t, suc(f), h, *ag, dX, top, bound, base, pt, eqt, cost)
                return witness(quality(X, M, h), B, under(bound), t, lt0, pack(ht, eqt, db, mask, weak_lt(above)))
            return cut(ga, cut(gb, predecessor(B, proj(db, 0), t, build)))
        return read_log(M, f, mlog, C, d, from_M)
    result = read_log(X, e, xlog, A, D0, from_X)
    return gens([X, M, e, f, h], intros(hs, result))


if __name__ == '__main__':
    certify(prove)
