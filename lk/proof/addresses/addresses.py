"""Small labels for every dyadic position. Different labels may name one position."""
from common import *
import transfer as T
import ranks as A
import smooth as S
import descend as DE
from field import vv
from row import many


def init(path):
    global Z, O, h, B, m, U, span, pk, rad, top, pars, hs
    T.init(path)
    Z, O, h, B, m, U = T.Z, T.O, T.h, T.B, T.m, T.U
    span = mul(B, suc(h))
    rad = A.pB
    top = hyp(A.address(h, U))
    pars = [h, B, U, m]
    hs = [A.smaller.f, A.base.f, A.powB.f, top.f]


def tag(k, n):
    i, x, f = vv(3820, 3)
    return Bex(i, suc(h), Bex(x, suc(U), Bex(f, B,
        conj(A.address(i, x), EQ(k, mul(x, f)), EQ(n, add(mul(B, i), f))))))


def same_address(i, x, y, px, py):
    def lt(a, b, p, q, less):
        return absurd(proj(p, 0), inst(proj(q, 1), a, less), EQ(x, y))
    return tri(x, y, lambda l: lt(x, y, px, py, l), lambda e: e, lambda l: lt(y, x, py, px, l))


def radix_single(b, p, n, i, f, j, g, lf, lg, e1, e2):
    ii = D.under(b, n, p, i, f, lf, e1)
    jj = D.under(b, n, p, j, g, lg, e2)
    same = D.compare(p, i, j, *ii, *jj)
    eq = combine(flip(e1), e2, lift(flip(same), lambda v: add(mul(b, v), g)))
    return same, cancel_left(eq, f, g)


def injective():
    k, t, n, i, x, f, j, y, g = vv(3823, 9)
    first, second = hyp(tag(k, n)), hyp(tag(t, n))

    def seen(_, lx, lf, a, __, ly, lg, b):
        ax, ek, en = split(a, 3)
        ay, et, em = split(b, 3)
        ij, fg = radix_single(B, rad, n, i, f, j, g, lf, lg, en, em)
        xy = same_address(i, x, y, ax, rw(flip(ij), lambda z: A.address(z, y), ay))
        return combine(ek, lift(xy, lambda z: mul(z, f)), lift(fg, lambda z: mul(y, z)), flip(et))
    result = wrap_ex(first, [i, x, f], lambda *a: wrap_ex(second, [j, y, g], lambda *b: seen(*a, *b)))
    return gens([k, t, n], intros([first.f, second.f], result))


def cover():
    k, t, n, i, x, f, y = vv(3823, 7)
    div = DE.divide(S.dy_half())
    single = A.least()
    base_rank = at(gens([T.Q, T.M], T.initial()), B, m)
    step_rank = apply(at(gens([T.Q, T.M], intros([T.dq.f, T.eqn.f, T.big.f], T.advance())), B, m),
                     A.powB, A.base, A.large)
    lk = hyp(LT(k, suc(U)))
    dk = hyp(S.dy(k))
    target = Bex(n, span, tag(k, n))
    missing = hyp(-target)

    def label(i, x, f, li, lx, lf, ax, prod):
        j = add(mul(B, i), f)
        lt = lt_le(H(flip(D.succmul(B, i)), D.add_l(mul(B, i), lf)),
                 D.times_l(rad, D.discard(i, suc(h), li)))
        data = intro_exists(tag(k, j), [(i, li), (x, lx), (f, lf)], pack(ax, prod, refl(j)))
        return give(target, j, lt, data)

    def claim(i):
        return IF(LT(i, suc(h)), Bex(x, suc(k), A.address(i, x)))

    def earliest(i, z, le, rank):
        goal = Bex(x, suc(k), A.address(i, x))
        small = le_lt(le, lk)
        exists = use(at(single, i), give(A.present(i, U), z, small, rank))

        def got(ly, ay):
            bad = hyp(LT(k, y))
            smaller = le_lt(le, bad)
            minus = inst(proj(ay, 1), z, smaller)
            bound = prove_by_contra(bad.f, rank, minus)
            return give(goal, y, D.bounded_succ(bound), ay)
        return get(exists, y, got)
    start = intro(LT(Z, suc(h)), earliest(Z, O, use(pa(7, k), proj(dk, 0)), base_rank))
    cond = hyp(LT(suc(i), suc(h)))
    less = use(at(D.pred, i, h), cond)
    li = lt_trans(less, at(D.gt, h))
    old = use(hyp(claim(i)), li)

    def found(lx, addr):
        dy = proj(proj(addr, 0), 0)
        px = proj(dy, 0)
        divisible = apply(at(div, x, k), D.from_succ(x, k, lx), dy, dk)
        bad = hyp(LT(k, mul(B, x)))

        def contradict(_, e):
            # x*f=k<B*x. Hence this slot already has a label at i.
            upper = H(pa(12, B, x), L(flip(e), bad))
            lf = prove_by_contra(LE(B, f), upper, D.times_l(px, hyp(LE(B, f))))
            return label(i, x, f, li, restrict_to(lx, lk), lf, addr, flip(e))
        bound = prove_by_contra(bad.f, get(divisible, f, contradict), missing)
        return earliest(suc(i), mul(B, x), bound, use(at(step_rank, i, x), proj(addr, 0)))

    def restrict_to(lx, lk):
        return le_lt(D.from_succ(x, k, lx), lk)
    step = intro(cond.f, get(old, x, found))
    last = inst(induction(i, claim(i), start, step), h, at(D.gt, h))

    def finish(lx, ax):
        same = same_address(h, x, U, ax, top)
        eq = D.anti(D.from_succ(k, U, lk), D.from_succ(U, k, L(same, lx)))
        return label(h, U, O, at(D.gt, h), at(D.gt, U), A.large, top, trans(eq, flip(pa(10, U))))
    done = get(last, x, finish)
    return gen(k, intros([lk.f, dk.f], prove_by_contra(missing.f, done, missing)))


def prove():
    return gens(pars, intros(hs, pair(cover(), injective())))


if __name__ == '__main__':
    import sys
    init(sys.argv[1])
    W.finish(prove())
