"""Finite digit places and their actual realization at the projection radix."""
from rank_table import *
from raised import growth_le, grow_product, grow_le


def place(a, d):
    return literal(211, [a], d)


def laws0(K, J, L, F=place):
    a, d, r = vv(4020, 3)
    O, Z = W.O, W.Z
    return [LT(Z, K), LT(Z, L), F(Z, O),
       every([(d, suc(L))], [F(Z, d)], EQ(d, O)),
       Ball(a, suc(J), Bex(d, suc(L), F(a, d))),
       every([(a, J), (d, suc(L))], [F(a, d)], AND(LE(mul(K, d), L), F(suc(a), mul(K, d)))),
       every([(a, J), (d, suc(L))], [F(suc(a), d)], Bex(r, suc(L), AND(F(a, r), EQ(mul(K, r), d))))]


def actual_place(q, m, Q, a, d):
    y = V(4023)
    return Bex(y, suc(Q), AND(rank(q, m, a, y), EQ(rep(y, 16), d)))


def pow_unit():
    val = refl(W.O)
    for _ in range(16):
        val = trans(lift(val, square), pa(10, W.O))
    return val


def prove():
    q, m, J, Q, x, y = vv(4024, 6)
    a, d, r = vv(4020, 3)
    K, L = rep(q, 16), rep(Q, 16)
    Z, O = W.Z, W.O
    hs = base_laws(q, m, J, Q)
    lj, eq, dy, top, zero = map(hyp, hs)
    unit, av, one, grow = split(apply(at(reuse.copy('rank_table'), q, m, J, Q), *map(hyp, hs)), 4)
    pQ = proj(proj(top, 0), 0)
    pq = proj(dy, 0)

    def f(a, d):
        return actual_place(q, m, Q, a, d)

    def mult0(y):
        return grow_product(q, y, 16, None)
    have = give(f(Z, O), O, D.bounded_succ(use(pa(7, Q), pQ)), pair(unit, pow_unit()))

    def base(lx, body):
        rank0, hit = split(body)
        return combine(flip(hit), lift(use(inst(zero, x, lx), rank0), lambda t: rep(t, 16)), pow_unit())
    first = intro_all([(d, suc(L))], intro(f(Z, d), get(hyp(f(Z, d)), x, base)))

    def found(lx, rx):
        up = D.bounded_succ(growth_le(D.from_succ(x, Q, lx), 16))
        return intro_exists(Bex(d, suc(L), f(a, d)), [(rep(x, 16), up), (x, lx)], pair(rx, refl(rep(x, 16))))
    total = intro_all([(a, suc(J))], get(inst(av, a, hyp(LT(a, suc(J)))), x, found))
    la = hyp(LT(a, J))

    def advance(lx, data):
        hx, hit = split(data)
        small, after = split(use(many(grow, (a, la), (x, lx)), hx))
        value = trans(mult0(x), lift(hit, lambda v: mul(K, v)))
        return pair(left(value, growth_le(small, 16)), give(f(suc(a), mul(K, d)), mul(q, x), D.bounded_succ(small), pair(after, value)))
    step = intro_all([(a, J), (d, suc(L))], intro(f(a, d), get(hyp(f(a, d)), x, advance)))
    prev = apply(at(reuse.copy('rank_step'), J, q, m), lj, eq, dy)

    def descend(lx, data):
        hx, hit = split(data)

        def select(ly, prior):
            e, mark = split(prior)
            val = combine(flip(mult0(y)), lift(e, lambda v: rep(v, 16)), hit)
            sy = lt_trans(ly, lx)
            upper = D.bounded_succ(growth_le(D.from_succ(y, Q, sy), 16))
            entry = give(f(a, rep(y, 16)), y, sy, pair(mark, refl(rep(y, 16))))
            goal = Bex(r, suc(L), AND(f(a, r), EQ(mul(K, r), d)))
            return give(goal, rep(y, 16), upper, pair(entry, val))
        return get(apply(at(prev, a, x), le_lt(D.discard(a, J, la), lj), hx), y, select)
    back = intro_all([(a, J), (d, suc(L))], intro(f(suc(a), d), get(hyp(f(suc(a), d)), x, descend)))
    out = pack(lt_le(pq, grow_le(pq, 16)), lt_le(pQ, grow_le(pQ, 16)), have, first, total, step, back)
    assert out.f == conj(*laws0(K, J, L, f))
    return gens([q, m, J, Q], intros(hs, out))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
