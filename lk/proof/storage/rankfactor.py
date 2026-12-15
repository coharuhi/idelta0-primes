"""Split a witnessed rank below the residue wrap point."""
from field import *
import ranks as Rk, transfer as X, smooth as Y


def init_rank(path):
    X.init(path)
    W.subst_lemma = cache(W.subst_lemma)
    X.Q, X.M, X.dq, X.pm, X.eqn, X.big = Rk.B, Rk.m, Rk.powB, Rk.pB, Rk.base, Rk.large
    P.init()


def build():
    h, b, U, m = Rk.h, Rk.B, Rk.U, Rk.m
    Z, O = W.Z, W.O
    i, j, x, t, u, v = vv(2670, 6)

    def split_at(k, x):
        return Bex(u, suc(x), Bex(v, suc(x), conj(Rk.rank(i, u), Rk.rank(k, v), EQ(mul(u, v), x))))

    def step(k):
        return IF(LT(add(i, k), m), Ball(x, suc(U), IF(Rk.rank(add(i, k), x), split_at(k, x))))

    def close(k, p):
        return intro(LT(add(i, k), m), intro_all([(x, suc(U))], intro(Rk.rank(add(i, k), x), p)))
    seen = hyp(Rk.rank(add(i, Z), x))
    here = rw(pa(1, i), lambda a: Rk.rank(a, x), seen)
    pos = proj(proj(here, 0), 0)
    base = close(Z, intro_exists(split_at(Z, x), [(x, at(D.gt, x)), (O, D.bounded_succ(use(pa(7, x), pos)))],
                               pack(here, X.initial(), pa(10, x))))
    top = hyp(LT(add(i, suc(j)), m))
    eq = flip(pa(2, i, j, O))
    sm = L(eq, top)
    node = rw(eq, lambda z: Rk.rank(z, x), hyp(Rk.rank(add(i, suc(j)), x)))
    drop = apply(at(X.prior, add(i, j), x), sm, node)
    prev = use(hyp(step(j)), lt_trans(at(D.gt, add(i, j)), sm))
    grow = X.advance()

    def before(lt, info):
        et, prior = split(info)
        small = lt_trans(lt, hyp(LT(x, suc(U))))
        sub = use(inst(prev, t, small), prior)

        def pair0(lu, lv, p):
            first, second, link = split(p, 3)
            new = use(at(grow, j, v), second)
            product = combine(flip(pa(11, u, b, v)), lift(pa(12, u, b), lambda z: mul(z, v)), pa(11, b, u, v),
                            lift(link, lambda z: mul(b, z)), et)
            bound = right(product, D.factor(proj(proj(first, 0), 0), mul(b, v)))
            return intro_exists(split_at(suc(j), x), [(u, lt_le(lu, D.add_r(weak_lt(lt), O))),
                   (mul(b, v), D.bounded_succ(bound))], pack(first, new, product))
        return wrap_ex(sub, [u, v], pair0)
    full = induction(j, step(j), base, close(suc(j), get(drop, t, before)))
    return gens([h, b, U, m], intros(Rk.conditions()[:3], gen(i, full)))


if __name__ == '__main__':
    init_rank(sys.argv[1])
    W.finish(build())
