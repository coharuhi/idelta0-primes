"""Pay the projection and interval budgets simultaneously at P=12."""
from conditional import *
from word_average import num


def power(q, k):
    if k == 1:
        return q
    a = power(q, k // 2)
    return mul(a, a) if k % 2 == 0 else mul(q, mul(a, a))


def sizes(q, d):
    D0 = power(q, 12)
    C = mul(mul(q, q), D0)
    A = mul(power(q, 10), d)
    e = mul(power(q, 4), d)
    return D0, C, A, e


def local(q, d, T, v, z):
    D0, C, A, e = sizes(q, d)
    scale = mul(C, A)
    s = add(T, twice(d))
    raw = add(add(add(T, mul(q, d)), mul(power(q, 3), z)), mul(power(q, 3), d))
    return AND(LE(mul(scale, z), add(mul(s, s), mul(scale, d))), LE(mul(q, mul(C, v)), raw))


def budget0(q, d, T, v, z):
    D0, C, A, e = sizes(q, d)
    return Bex(z, suc(mul(C, A)), local(q, d, T, v, z))


def prove():
    q, d, J, T, v, z = vv(960, 6)
    D0, C, A, e = sizes(q, d)
    eq, adj, derive = setup_normal()
    Z, O = W.Z, W.O
    hs = [LE(num(12), q), LT(Z, d), LE(suc(J), q)]
    big, pos, thin = map(hyp, hs)
    two = twice(O)
    low = derive(two, q, pa(5, num(10)), big)
    pq = lt_le(le_lt(pa(5, O), at(D.gt, O)), low)

    def climb(a, b):
        if a == b:
            return pa(15, power(q, a))
        first = D.factor(pq, power(q, a))
        first = adj(first, power(q, a), power(q, a + 1))
        if a + 1 == b:
            return first
        return le_le(first, climb(a + 1, b))

    def positive(k):
        return lt_le(pq, climb(1, k))

    def prod0(x, y):
        return L(pa(9, D.data(x)[1]), D.mul_l(x, y))
    posA = prod0(positive(10), pos)
    posC = prod0(positive(2), positive(12))
    pc = prod0(posC, posA)
    square = mul(q, q)
    one = derive(O, q, pa(5, num(11)), big)
    inc = derive(suc(square), power(q, 4), one, climb(1, 2), P.scale(square, low), climb(3, 4))
    delta = adj(P.scale(d, inc), mul(suc(square), d), e)
    le4 = derive(num(4), q, pa(5, num(8)), big)
    ratio = derive(twice(twice(suc(J))), power(q, 6), *[thin] * 4, P.scale(q, le4), climb(2, 6))
    cost = adj(P.scale(e, ratio), twice(mul(twice(suc(J)), e)), A)
    print("parameters", W.proofs, flush=True)
    scale = mul(C, A)
    Tcap = twice(mul(square, A))
    lt = hyp(LT(T, suc(Tcap)))
    bound = adj(P.scale(D0, D.from_succ(T, Tcap, lt)), mul(D0, T), mul(num(2), scale))
    enough = adj(le_le(low, climb(1, 12)), num(2), D0)
    s = add(T, twice(d))
    raw = hyp(budget0(q, d, T, v, z))
    rule = at(reuse.copy('density_budget'), scale, D0, q, T, d, s, z, mul(power(q, 3), d), mul(C, v))

    def unpacked(lz, items):
        cross, union = split(items)
        D2 = mul(D0, D0)
        exact = same_le(eq(mul(D2, d), scale))
        rest = same_le(eq(mul(D2, mul(power(q, 3), d)), mul(power(q, 3), scale)))
        section = same_le(eq(s, add(T, mul(num(2), d))))
        last = split(apply(rule, pc, enough, big, bound, exact, section, cross, rest, union), 3)[2]
        aligned = adj(last, mul(D2, mul(mul(q, C), v)), mul(D2, add(T, e)))
        return cancel_times(prod0(positive(12), positive(12)), aligned)
    pr = get(raw, z, unpacked)
    law = gen(v, intro_all([(T, suc(Tcap))], intro(raw.f, pr)))
    return gens([q, d, J], intros(hs, pack(low, posA, delta, cost, law)))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
