"""A common integral cutoff for all pair estimates. Pay one unit before rounding."""
from tree_blocks import *


def prove():
    C, A, K, R0, z, i, u, r = vv(1520, 8)
    B = mul(C, A)
    Z = W.Z
    eq, adj, derive = setup_normal()
    pos = hyp(LT(Z, B))
    pk = hyp(LT(Z, K))
    li = hyp(LT(i, suc(mul(K, A))))
    paid = hyp(LE(add(mul(B, mul(C, i)), mul(B, K)), mul(K, R0)))

    def target(z):
        good = every([(i, suc(mul(K, A)))], [paid.f], LE(mul(C, i), mul(K, z)))
        return AND(LE(mul(B, z), R0), good)
    goal = Bex(z, suc(B), target(z))

    def out(z, lz, one, two):
        return give(goal, z, lz, pair(one, intro_all([(i, suc(mul(K, A)))], intro(paid.f, two))))

    def exact(lu, lr, data):
        low, strict = D.under(B, R0, pos, u, r, lr, data)

        def cap(le):
            price = le_le(P.scale(B, le), low)
            result = adj(P.scale(C, D.from_succ(i, mul(K, A), li)), mul(C, i), mul(K, B))
            return out(B, at(D.gt, B), price, result)

        def proper(lt):
            short = le_lt(paid, D.mul_l(pk, strict))
            bad = hyp(LT(mul(K, u), mul(C, i)))
            conflict = derive(mul(K, mul(B, suc(u))), add(mul(B, mul(C, i)), mul(B, K)), P.scale(B, weak_lt(bad)))
            result = prove_by_contra(bad.f, short, conflict)
            return out(u, lt_trans(lt, at(D.gt, B)), low, result)
        return by_cases(LT(u, B), proper, cap)
    answer = wrap_ex(at(use(at(D.div, B), pos), R0), [u, r], exact)
    return gens([C, A, K, R0], intros([pos.f, pk.f], answer))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
