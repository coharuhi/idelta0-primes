"""The unsigned ceiling at the leaves increases by at most one local fee per level."""
from tree_data import *
from xormask import xor
from locations import branch


def test_node(k, y, v):
    return tagged(292, [k, y], v)


def core_rules(n, u, A, e, loc=mask_at, T=test_node):
    k, y, l, r, a, b, d = vv(3302, 7)
    cap = suc(A)
    full = Ball(k, suc(n), Ball(y, u, Bex(a, cap, T(k, y, a))))
    idx = [(k, n), (y, u), (l, u), (r, u), *ran([a, b, d], cap)]
    facts = [branch(n, u, loc, k, y, l, r), T(suc(k), y, a), T(k, l, b), T(k, r, d)]
    step = every(idx, facts, pairlaw(a, b, d, e))
    return full, step


def prove():
    n, u, A, e, C = vs = vv(1370, 5)
    k, y, l, r, a, b, d, z = vv(1375, 8)
    cap = suc(A)
    fr = core_rules(n, u, A, e)
    idx = [(y, u), (a, cap)]

    def val(k):
        return test_node(k, y, a)

    def high(k):
        return add(C, mul(k, e))

    def goal(k):
        return every(idx, [val(k)], LE(a, high(k)))

    def pred(k):
        return IF(LE(k, n), goal(k))
    hs = [dy(u), layout(u, n, mask_at)[0], *fr, every(idx, [val(W.Z)], LE(a, C))]
    dy0, edges, full, step, leaves = map(hyp, hs)
    ly, la = [p for x, p in slots0(idx)]
    simple = use(many(leaves, *slots0(idx)), hyp(val(W.Z)))
    base = right(flip(trans(lift(trans(pa(12, W.Z, e), pa(9, e)), lambda i: add(C, i)), pa(1, C))), simple)
    start = intro(LE(W.Z, n), intro_all(idx, intro(val(W.Z), base)))
    upper = hyp(LE(suc(k), n))
    lk = lt_le(at(D.gt, k), upper)
    old = use(hyp(pred(k)), weak_lt(lk))

    def edit(i, v):
        return xor(bit(i, y), EQ(i, z)) if v == W.Z else R(i, v)
    changed = proj(law(expand.copy('cube', edit), u, dy0), 0)
    pa0 = hyp(val(suc(k)))

    def shifted(lz, record):
        def alternate(lr, inverse):
            gate = give(W.expr[-branch(n, u, mask_at, k, y, y, r)][2] * (-1), z, lz, pair(proj(record, 1), inverse))
            at_y = law(full, k, lt_trans(lk, at(D.gt, n)), y, ly)
            at_r = law(full, k, lt_trans(lk, at(D.gt, n)), r, lr)

            def compare(lb, left_record, ld, right_record):
                p = law(old, y, ly, b, lb, left_record)
                q = law(old, r, lr, d, ld, right_record)
                ref = law(step, k, lk, y, ly, y, ly, r, lr, a, la, b, lb, d, ld, pair(refl(y), gate), pa0, left_record, right_record)
                half = proj(ref, 0)
                data = setup_normal()[2](mul(twice(W.O), a), mul(twice(W.O), high(suc(k))), half, p, q)
                return cancel_times(twice_pos(pa(6)), data)
            return get(at_y, b, lambda lb, left_record: get(at_r, d, lambda ld, right_record: compare(lb, left_record, ld, right_record)))
        return get(changed, r, alternate)
    ceiling = get(inst(edges, k, lk), z, shifted)
    advance = intro(upper.f, intro_all(idx, intro(pa0.f, ceiling)))
    result = law(induction(k, pred(k), start, advance), n, pa(15, n))
    return gens(vs, intros(hs, result))


if __name__ == '__main__':
    run(prove)
