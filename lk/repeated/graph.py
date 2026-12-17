"""One layer of the literal interval graph, with explicit bound names."""
import write as W


def layer(local, bank, h, B, U, b, length, s, val, inner, reads=None):
    """After substituting start and u in the lower graph, wrap one tape."""
    zero, one = W.Z, W.O
    eq, lt, plus, mul, suc = W.EQ, W.LT, W.add, W.mul, W.suc
    both, every, some = W.AND, W.Ball, W.Bex
    X, Y, k, w, l, z, a, q, _ = local

    def rank(j, n):
        even = some(k, suc(X), eq(plus(k, k), X))
        dy = both(lt(zero, n), every(X, suc(n), every(Y, suc(n),
                  W.IF(eq(mul(X, Y), n), W.IF(lt(one, X), even)))))
        return both(dy, some(w, suc(n), both(eq(plus(n, w), plus(one, mul(B, w))),
                    some(l, suc(n), eq(w, plus(mul(b, l), j))))))

    def read(c, j, y):
        digit = plus(mul(B, q), y)
        place = both(rank(j, z), every(a, z, -rank(j, a)))
        bounds = both(-lt(c, mul(z, digit)), lt(c, mul(z, suc(digit))))
        result = some(z, suc(U), both(place, some(q, suc(c), bounds)))
        if reads is not None:
            reads.add(abs(result))
        return result

    c, j, x, y, start, u = bank
    offset = plus(s, mul(j, length))
    child = some(start, suc(offset), both(eq(start, offset), inner))
    step = every(u, B, W.IF(child, eq(y, plus(x, u))))
    row = both(read(c, j, x), both(read(c, suc(j), y), step))
    rows = every(j, h, some(x, B, some(y, B, row)))
    tape = some(c, mul(B, U), both(read(c, zero, zero), both(rows, read(c, h, val))))
    ok = lt(h, suc(h))
    return both(W.IF(ok, tape), W.OR(ok, eq(val, zero)))


def seed(start, value, cutoff, weight):
    yes = W.LT(start, cutoff)
    return W.AND(W.IF(yes, weight), W.OR(yes, W.EQ(value, W.Z)))


def clip(e, N, t, v, inner):
    active = W.LT(e, W.suc(N))
    return W.Bex(e, W.suc(t), W.AND(W.EQ(e, t), W.AND(W.IF(active, inner),
                 W.OR(active, W.EQ(v, W.Z)))))


def powers(h, depth):
    scale = [h]
    for _ in range(depth):
        scale.append(W.mul(scale[-1], scale[-1]))
    return scale


def length_at(h, depth, index):
    """The length entering leaf index, left to right, starting with 1."""
    scale = powers(h, depth)
    L = W.O
    for d in reversed(range(depth)):
        if index & (1 << d):
            L = W.mul(scale[d], L)
    return L
