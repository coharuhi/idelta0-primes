"""Both directions of a small-index rank computation at an arbitrary dyadic radix."""
from domains import *
from word_average import num


def square(t):
    return mul(t, t)


def rep(t, k):
    for _ in range(k):
        t = square(t)
    return t


def balance(lhs, rhs, *es):
    return D.anti(AC.derive(lhs, rhs, *[same_le(e) for e in es]), AC.derive(rhs, lhs, *[same_le(flip(e)) for e in es]))


def mult(prod, p, q):
    return use(at(use(at(prod, D.data(proj(p, 0))[1]), p), D.data(proj(q, 0))[1]), q)


def prove():
    B, m, j, x, l, k = vv(1030, 6)
    Z, O = W.Z, W.O
    hs = [LT(Z, m), EQ(B, suc(m)), smooth.dy(B)]
    pm, base, dy = map(hyp, hs)
    eq, adj, derive = setup_normal()
    prod = smooth.products()
    v, w = vv(280, 2)

    def create(j, x, dx, a, b, la, lb, e, f):
        raw = rank(B, m, j, x)
        inner = -W.expr[-raw][2]
        tag = Bex(w, suc(x), EQ(a, add(mul(m, w), j)))
        return pair(dx, give(inner, a, la, pair(e, give(tag, b, lb, f))))
    begin = create(Z, O, smooth.dy_one(), Z, Z, at(D.zgt, O), at(D.zgt, O), eq(add(O, Z), add(O, mul(B, Z))), eq(Z, add(mul(m, Z), Z)))
    old = hyp(rank(B, m, j, x))
    dx, info = split(old)
    bx = mul(B, x)
    next0 = mult(prod, dy, dx)

    def move(ll, wit):
        rel, res = split(wit)

        def advance(lk, value):
            a, c = add(x, l), add(l, k)
            le = derive(a, bx, D.from_succ(l, x, ll), *[P.scale(x, use(pa(7, m), pm)), P.scale(x, same_le(flip(base)))])
            le2 = le_le(D.plus_l(l, D.from_succ(k, x, lk)), left(pa(3, x, l), le))
            first = balance(add(bx, a), add(O, mul(B, a)), rel)
            second = balance(a, add(mul(m, c), suc(j)), rel, lift(base, lambda v: mul(v, l)), value)
            return create(suc(j), bx, next0, a, c, D.bounded_succ(le), D.bounded_succ(le2), first, second)
        return get(res, k, advance)
    grow = gens([j, x], intro(old.f, get(info, l, move)))
    return gens([B, m], intros(hs, pair(begin, grow)))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
