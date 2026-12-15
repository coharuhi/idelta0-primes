"""The scalar invariant for a full block of variance contraction. Both components are natural numbers."""
from meanbase import *
from large_normal import setup_normal


def contraction(a, E, x, y, r, s):
    p, q = twice(a), twice(suc(a))
    return LE(add(mul(p, y), mul(q, r)), add(add(mul(p, x), mul(q, s)), E))


def weighted(factor, cap, E, x, y):
    # factor * (2(x-y) - E) <= 2 cap
    return LE(mul(factor, twice(x)), add(twice(cap), mul(factor, add(twice(y), E))))


def block(a, q, M, E, i, x, y):
    b = suc(a)
    return weighted(mul(q, add(b, i)), mul(b, M), E, x, y)


def prove():
    a, q, M, E, i, x, y, r, s = vs = vv(1300, 9)
    b = suc(a)
    _, adj, derive = setup_normal()
    init = hyp(LE(x, M))
    result = weighted(W.O, M, E, x, y)
    base = derive(*W.expr[-result][2:0:-1], init, init, pa(5, E), pa(5, y), pa(5, y))
    start = hyp(weighted(q, M, E, x, y))
    entry = adj(P.scale(b, start), *W.expr[-block(a, q, M, E, W.Z, x, y)][2:0:-1])
    old = hyp(block(a, q, M, E, i, x, y))
    step = hyp(contraction(a, E, x, y, r, s))
    first = P.scale(mul(a, add(b, suc(i))), old)
    second = P.scale(mul(mul(q, add(b, i)), add(b, suc(i))), step)
    # The unspent term is 2 b M (1+i).
    residual = pa(5, mul(twice(mul(b, M)), suc(i)))
    target = block(a, q, M, E, suc(i), r, s)
    factor = mul(b, add(b, i))
    lhs, rhs = W.expr[-target][2:0:-1]
    raw = derive(mul(factor, lhs), mul(factor, rhs), first, second, residual)
    pos = at(D.zgt, a)
    extra = lt_le(pos, D.in_sum(b, i))
    good = L(pa(9, b), D.mul_l(pos, extra))
    advance = cancel_times(good, raw)
    last = hyp(block(a, q, M, E, b, x, y))
    goal = weighted(twice(q), M, E, x, y)
    left0, right0 = W.expr[-goal][2:0:-1]
    end = cancel_times(pos, adj(last, mul(b, left0), mul(b, right0)))
    results = pack(intro(init.f, base), intro(start.f, entry), intros([old.f, step.f], advance), intro(last.f, end))
    return gens(vs, results)


if __name__ == '__main__':
    run(prove)
