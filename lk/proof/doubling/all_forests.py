"""Supply the prefix, first-hit and independent forests, including the shared full prefix."""
from main_trees import *


def distinct(a, b):
    # Used only on known small constants, with a < b.
    return neq(lt_le(at(D.gt, a), setup_normal()[2](suc(a), b, pa(5, num(value(b) - value(a) - 1)))))


def value(t):
    if t == W.Z:
        return 0
    if t == W.O:
        return 1
    _, a, b = W.expr[t]
    return value(a) + value(b)


def forest_flag(ctx, j, p, i, Y, t, c, l, a, y):
    q, m0, C, s, f = coords(ctx)
    first, second, third = forest_marks(ctx, j, p, i, Y, c, l, a, y)
    if t == W.Z:
        image = first_pred(ctx, j, appended(ctx, p, a), i, mul(ctx[4], Y), y)
        return choice(EQ(c, q), image, first)
    return second if t == W.O else third


def block_agree(N, s, p):
    t, k, v = vv(1310, 3)
    return intro_all([(t, suc(N)), (k, N), (v, suc(s))], intros([dy(t), LE(mul(t, suc(k)), N)], p))


def forest_data():
    j, p, i, Y = vv(3463, 4)
    return j, p, i, Y


def at_section(ctx, j, Y):
    q, m0, C, s, f = coords(ctx)
    return [LT(j, ctx[3]), LT(Y, suc(ctx[2])), rank(q, m0, j, Y)]


def prove(main):
    setup_arrays()
    fields, ctx, fs = base_keys()
    h, b, Q, J, r, aux = ctx
    q, m0, C, s, f = coords(ctx)
    K = rep(q, 16)
    j, p, i, Y = cols = forest_data()
    M = mul(C, Y)
    c, l = vv(1534, 2)
    a = V(1319)
    t, k, v = vv(1310, 3)
    hs = outer_hs(*fields)
    ready = hyp(ready_formula(ctx))
    extra = at_section(ctx, j, Y)
    lj, ly, ry = base = tuple(map(hyp, extra))
    upper = P.scale(C, last_le(ly))
    js = lt_trans(lj, at(D.gt, J))
    small = hyp(-EQ(c, q))
    full = hyp(EQ(c, q))

    def build(kind, second0, shared=False):
        key = alternate(kind, j, p, i, Y, c, second0, a)
        dst = col(ctx, j, p, i, Y, kind, c, second0, a)
        G = lambda y: forest_flag(ctx, j, p, i, Y, kind, c, second0, a, y)
        prev = appended(ctx, p, a)
        root = at_root(ctx, j, prev, suc(j), i, v)
        gate = conj(EQ(kind, W.Z), EQ(c, q), EQ(t, M))
        first = at_main(ctx, j, prev, suc(j), i)(t, k, v)
        secondary = tree_slot(ctx, key)(t, k, v)
        join = AND(EQ(kind, W.Z), EQ(c, q))
        alternate0 = choice(join, first, secondary)
        if shared:
            src = parent(ctx, j, prev, suc(j), i, M)
            F = lambda y: first_pred(ctx, j, prev, i, mul(r, Y), y)
            actual = proj(law(main, *fs, j, prev, i, Y, *map(hyp, hs), ready, js, ly, ry), 1)
            tree = law(actual, j, js, Y, ly, ry)

            def main0(e):
                active = pack(refl(W.Z), full, e)
                return combine_iff(decide(e.f, root, first, e), reflect(decide(gate, root, alternate0, active)))

            def inside(ne):
                inactive = prove_by_contra(gate, split(hyp(gate), 3)[2], ne)
                choose0 = decide(join, first, secondary, pair(refl(W.Z), full))
                match0 = combine_iff(decide(gate, root, alternate0, inactive), choose0)
                return combine_iff(decide(-ne.f, root, first, ne), reflect(match0))
            same = by_cases(EQ(t, M), main0, inside)
            flags = reflect(decide(full.f, F(k), forest_marks(ctx, j, p, i, Y, c, second0, a, k)[0], full))
        else:
            src = tree_slot(ctx, key)
            F = lambda y: signal(ctx, key, y)
            tree = law(ready, *key, M, upper)

            def no(e):
                if kind == W.Z:
                    return prove_by_contra(e, split(hyp(e), 3 if e == gate else 2)[1], small)
                return prove_by_contra(e, proj(hyp(e), 0), neflip(distinct(W.Z, kind)))
            outside = decide(gate, root, alternate0, no(gate))
            same = reflect(combine_iff(outside, decide(join, first, secondary, no(join))))
            pre, fresh, both0 = forest_marks(ctx, j, p, i, Y, c, second0, a, k)
            top0 = by_height(ctx, j, p, i, Y, k)
            tail = choice(EQ(kind, W.O), fresh, both0)
            rest = choice(EQ(kind, W.Z), pre, tail)
            active = decide(EQ(kind, num(3)), top0, rest, distinct(kind, num(3)))
            if kind == W.Z:
                old = decide(EQ(kind, W.Z), pre, tail, refl(W.Z))
                real = first_pred(ctx, j, prev, i, mul(r, Y), k)
                new = reflect(decide(full.f, real, pre, small))
            else:
                old = decide(EQ(kind, W.Z), pre, tail, neflip(distinct(W.Z, kind)))
                cond = refl(W.O) if kind == W.O else neflip(distinct(W.O, kind))
                new = decide(EQ(kind, W.O), fresh, both0, cond)
            flags = combine_iff(active, combine_iff(old, new))
        distinguish(same.f, iff(src(t, k, v), dst(t, k, v)))
        distinguish(flags.f, iff(F(k), G(k)))
        return transfer(tree, block_agree(M, s, same), intro_all([(k, M)], flags), M, s, f, src, dst, F, G)
    first = by_cases(full.f, lambda _: build(W.Z, W.Z, True), lambda _: build(W.Z, W.Z))
    union = intro_all([(c, suc(q)), (a, K)], first)
    fresh = intro_all([(c, q), (l, suc(c)), (a, K)], build(W.O, l))
    joint = intro_all([(c, q), (l, c), (a, K)], build(twice(W.O), l))
    return gens([*fs, *cols], intros([*hs, ready.f, *extra], pack(union, fresh, joint)))


if __name__ == '__main__':
    certify(prove)
