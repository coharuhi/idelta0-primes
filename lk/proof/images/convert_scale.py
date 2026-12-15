"""Round a value in [0,D] to [0,A] without disturbing constant leaves."""
from tree_blocks import *


def floored(D0, A, x, y):
    return AND(LE(mul(D0, y), mul(A, x)), LT(mul(A, x), mul(D0, suc(y))))


def prove():
    n, A, g, x, y, v, w, u, r, z, b, h = vv(1900, 12)
    Z, O = W.Z, W.O
    eq, adj, derive = setup_normal()
    pos = hyp(LT(Z, n))

    def f(x, y):
        return floored(n, A, x, y)
    lx = hyp(LT(x, suc(n)))

    def get0(lv, lr, p):
        lo, hi = D.under(n, mul(A, x), pos, v, r, lr, p)
        limit = adj(P.scale(A, D.from_succ(x, n, lx)), mul(A, x), mul(n, A))
        small = D.bounded_succ(cancel_times(pos, le_le(lo, limit)))
        return give(Bex(v, suc(A), f(x, v)), v, small, pair(lo, hi))
    supply = wrap_ex(at(use(at(D.div, n), pos), mul(A, x)), [v, r], get0)
    have = intro_all([(x, suc(n))], supply)

    def same(x, y, v):
        return D.compare(pos, y, v, *split(hyp(f(x, y))), *split(hyp(f(x, v))))
    unique = gens([x, y, v], intros([f(x, y), f(x, v)], same(x, y, v)))

    def point(x, v):
        hi = D.mul_l(pos, at(D.gt, v))
        ok = pair(adj(pa(15, mul(n, v)), mul(n, v), mul(A, x)), L(eq(mul(n, v), mul(A, x)), hi))
        return gen(y, intro(f(x, y), apply(at(unique, x, y, v), hyp(f(x, y)), ok)))
    low, high = point(Z, Z), point(n, A)
    fee = hyp(LE(mul(A, g), n))

    def row(x, y):
        return split(hyp(f(x, y)))
    a0, a1 = row(x, y)
    b0, b1 = row(u, v)
    c0, c1 = row(z, w)
    hi, lo = split(hyp(pairlaw(x, u, z, g)))
    goal = pairlaw(y, v, w, twice(O))

    def side0(tag, *charges):
        dest = proj(hyp(goal), tag)
        right0, left0 = D.data(dest)
        return cancel_times(pos, derive(mul(n, left0), mul(n, right0), P.scale(A, hi if tag == 0 else lo), fee, fee, *charges))
    upper = side0(0, a0, a0, weak_lt(b1), weak_lt(c1))
    lower = side0(1, b0, c0, weak_lt(a1), weak_lt(a1))
    comparison = gens([x, y, u, v, z, w], intros([f(x, y), f(u, v), f(z, w), pairlaw(x, u, z, g)], pair(upper, lower)))
    return gens([n, A, g], intro(pos.f, pack(have, unique, low, high, intro(fee.f, comparison))))


if __name__ == '__main__':
    sums.init(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
