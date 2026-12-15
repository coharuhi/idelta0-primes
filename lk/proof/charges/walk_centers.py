"""Center successive walk counts at the actual roots. Construct the product tree for the mixed term."""
from word_data import *


def prove():
    x, u, w, s, e, r, t, F, y, b, a, d = vv(2465, 12)
    hs = two_hs(x, u, w, s, e)
    du, *rest = map(hyp, hs)
    n = row(x)
    c = mul(w, s)
    big = suc(c)
    fee = mul(w, e)
    old = apply(at(previous('walk_rows'), *frame(), x, u, w, s, e), du, *rest[:-1])
    roots, per_root = split(old)
    idx = ran([r, t], big)
    rr, rt = map(hyp, centers(x, w, s, r, t))
    lr, lt = [l for _, l in slots0(idx)]
    given = use(inst(per_root, r, lr), rr)

    def replace(token, v):
        tag, args = locate(token)
        if tag == 230 and len(args) == 2:
            return hit_next(*args)
        if tag == 231 and len(args) == 3:
            return node_next(*args, v)
        return R(token, v)
    fr = rest[3:12]
    nxt = law(expand.copy('word_tree', replace), *frame(), n, u, w, s, e, *fr, proj(du, 0), rest[-1])
    others, full, same, step, top, leaf = split(nxt, 6)
    high = use(inst(top, t, lt), rt)
    other_root = V(2477)
    only = use(many(high, (W.Z, proj(du, 0)), (other_root, hyp(LT(other_root, big)))), hyp(root_of(x, w, s, other_root, node_next)))
    only = intro_all([(other_root, big)], intro(root_of(x, w, s, other_root, node_next), only))
    # Work in the same integer units as the signed walk point, retaining arbitrary product scale F.
    T = aggregate(w, s, node_next)

    def subterm(token, v):
        tag, args = locate(token)
        if tag == 23 and len(args) == 2:
            return T(*args, v)
        return R(token, v)
    source = law(expand.copy('zero_product', subterm), n, u, c, fee, r, t, F, full, same, step, high, last_le(lr), last_le(lt))
    plus, minus, zero, point = split(source, 4)
    ly = hyp(LT(y, u))
    _, identify = split(inst(leaf, y, ly))
    width = suc(mul(w, W.O))
    count0 = hyp(count(w, lambda i: hit_next(i, y), b))
    bottom = use(inst(identify, b, hyp(LT(b, width))), count0)
    cap = suc(cross_bounds(c, fee, F)[0])
    items = ran([a, d], cap)
    read = use(many(point, (y, ly), (mul(s, b), proj(bottom, 0)), *slots0(items)), proj(bottom, 1))
    inputs, _ = body(read.f, [], 2)
    truth = apply(read, *map(hyp, inputs))

    def target(l):
        p, q = twice(t), twice(r)
        return EQ(add(a, mul(F, add(mul(p, p), mul(q, l)))), add(d, mul(F, add(mul(p, l), mul(q, p)))))
    eq0 = rw(eq(twice(mul(s, b)), mul(twice(s), b)), target, truth)
    assert eq0.f == scaled_cross(F, r, t, s, b, a, d)
    linked = intro_all([(y, u), (b, width), *items], intros([count0.f, *inputs], eq0))
    mixed = gen(F, pack(plus, minus, zero, linked))
    out = intro_all(idx, intros([rr.f, rt.f], pack(given, only, mixed)))
    return gens([*frame(), x, u, w, s, e], intros(hs, pack(roots, others, out)))


if __name__ == '__main__':
    run(prove)
