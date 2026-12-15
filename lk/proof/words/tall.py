"""Double the available height at a fixed radix by squaring the space."""
from common import *
import ranks as A
import transfer as X


def sq(x):
    return mul(x, x)


def init(path):
    global Z, O, h, B, m, U
    X.init(path)
    Z, O, h, B, m, U = W.Z, W.O, A.h, A.B, A.m, A.U
    X.Q, X.M, X.dq, X.pm, X.eqn, X.big = B, m, A.powB, A.pB, A.base, A.large


def grow():
    i, x, t, y = map(V, range(380, 384))

    def find(i, x):
        return A.present(twice(i), sq(x))

    def I(w):
        return IF(LT(w, m), Ball(x, suc(U), IF(A.rank(w, x), find(w, x))))
    lx = hyp(LT(x, suc(U)))

    def wrap(w, result):
        return intro(LT(w, m), gen(x, intros([lx.f, A.rank(w, x)], result)))
    px = proj(proj(hyp(A.rank(Z, x)), 0), 0)
    le = le_le(use(pa(7, x), px), D.factor(px, x))
    init = rw(flip(pa(1, Z)), lambda t: A.rank(t, O), X.initial())
    start = wrap(Z, give(find(Z, x), O, D.bounded_succ(le), init))
    fits = hyp(LT(suc(i), m))
    ih = use(hyp(I(i)), lt_trans(at(D.gt, i), fits))
    desc = apply(at(X.prior, i, x), fits, hyp(A.rank(suc(i), x)))
    step = X.advance()

    def before(lt, info):
        prod, rank = split(info)
        child = use(inst(ih, t, lt_trans(lt, lx)), rank)

        def after(ly, prev):
            by = mul(B, y)
            next_ = use(at(step, twice(i), y), prev)
            value = use(at(step, suc(twice(i)), by), next_)
            # (i+i)+2=(i+1)+(i+1)
            shift = combine(lift(pa(2, i, i, O), suc), lift(pa(3, i, suc(i)), suc), pa(2, suc(i), i, O))
            out = rw(shift, lambda j: A.rank(j, mul(B, by)), value)
            # B*(B*y) <= B*(B*t^2) = x^2.
            change = combine(lift(flip(pa(11, B, t, t)), lambda v: mul(B, v)),
                lift(pa(12, mul(B, t), t), lambda v: mul(B, v)),
                flip(pa(11, B, t, mul(B, t))), lift(prod, sq))
            enough = right(change, D.times_l(A.pB, D.times_l(A.pB, D.from_succ(y, sq(t), ly))))
            return give(find(suc(i), x), mul(B, by), D.bounded_succ(enough), out)
        return get(child, y, after)
    full = induction(i, I(i), start, wrap(suc(i), get(desc, t, before)))
    at_h = use(at(full, h), A.smaller)

    def found(lx, rx):
        def final(ly, ry):
            pos = proj(proj(rx, 0), 0)
            up = D.from_succ(x, U, lx)
            ge = le_le(D.times_l(pos, up), D.times_r(up, lt_le(pos, up)))
            fits = D.bounded_succ(le_le(D.from_succ(y, sq(x), ly), ge))
            return give(find(h, U), y, fits, ry)
        return get(use(inst(at_h, x, lx), rx), y, final)
    return gens([h, B, U, m], intros(A.conditions(), get(A.endpoint, x, found)))


if __name__ == "__main__":
    import sys
    init(sys.argv[1])
    W.finish(grow())
