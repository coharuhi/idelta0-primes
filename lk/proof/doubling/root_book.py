"""One reading for the grafted root is forced at every genuine rank."""
from rank_book import *
from guarded_factory import public
from halves import either


def interval_fields():
    h, m, J, Q = vv(1100, 4)
    return [h, V(141), m, J, Q]


def interval_context():
    h, b, m, J, Q = interval_fields()
    return [h, b, Q, J, V(930), V(977)]


def coords(ctx):
    h, b, Q, J, r, aux = ctx
    q = radix(up(h))
    return q, suc(up(h)), floor_size(q), rep(q, 6), twice(W.O)


def ready_formula(ctx):
    q, m0, H, s, f = coords(ctx)
    u = V(852)
    key = public()[6:]
    node = tree_slot(ctx, key)
    return W.All([*key, u], IF(LE(u, mul(H, ctx[2])), block_formula(node, u, s, f, lambda y: signal(ctx, key, y))))


def exact_table(fields):
    hs = outer_hs(*fields)
    return split(law(hyp(statement('rank_book')), *fields, *map(hyp, hs)), 3)


def same_at(flag, p):
    return equiv(flag, flag, p, p)


def decide(g, a, b, condition):
    src = choice(g, a, b)
    positive = condition.f == g
    assert positive or condition.f == -g
    yes = use(proj(hyp(src), int(not positive)), condition)
    if positive:
        back = pair(intro(g, hyp(a)), intro(-g, absurd(condition, hyp(-g), b)))
    else:
        back = pair(intro(g, absurd(hyp(g), condition, a)), intro(-g, hyp(b)))
    return equiv(src, a if positive else b, yes, back)


def root_match(ctx, j, p, i, X, level, lj, lx, rank0, solo):
    q, m0, C, s, f = coords(ctx)
    N = mul(C, X)
    node = at_main(ctx, j, p, level, i)
    graft = parent(ctx, j, p, level, i, N)
    t, k, v = vv(1310, 3)
    dt, fit = hyp(dy(t)), hyp(LE(mul(t, suc(k)), N))
    u = V(3895)

    def join0(e):
        limit = right(flip(e), fit)
        cap = cancel_times(proj(dt, 0), right(flip(pa(10, t)), limit))
        zero = D.anti(setup_normal()[2](k, W.Z, cap), pa(5, k))

        def top(raw):
            old = rw(e, lambda a: node(a, k, v), raw)
            return rw(zero, lambda b: node(N, b, v), old)
        root = at_root(ctx, j, p, level, i, v)
        have = give(root, X, lx, pair(rank0, top(hyp(node(t, k, v)))))

        def choose0(lu, info):
            rank1, pr = split(info)
            unique = law(solo, j, lj, u, lu, X, lx, rank1, rank0)
            fixed = rw(unique, lambda a: node(mul(C, a), W.Z, v), pr)
            old = rw(flip(zero), lambda b: node(N, b, v), fixed)
            return rw(flip(e), lambda a: node(a, k, v), old)
        root0 = equiv(node(t, k, v), root, have, get(hyp(root), u, choose0))
        return combine_iff(root0, reflect(decide(e.f, root, node(t, k, v), e)))

    def inner(ne):
        return reflect(decide(-ne.f, at_root(ctx, j, p, level, i, v), node(t, k, v), ne))
    agree = by_cases(EQ(t, N), join0, inner)
    out = intro_all([(t, suc(N)), (k, N), (v, suc(s))], intros([dt.f, fit.f], agree))
    distinguish(out.f, matches(N, s, node, graft))
    return out


def generic_vars():
    return vv(3430, 7)


def base_keys():
    fields = interval_fields()
    ctx = interval_context()
    return fields, ctx, [*fields, *ctx[4:]]


def prove(book):
    setup_arrays()
    fields, ctx, fs = base_keys()
    h, b, Q, J, r, aux = ctx
    j, p, i, X, level, *_ = generic_vars()
    q, m0, C, s, f = coords(ctx)
    hs = outer_hs(*fields)
    table = split(law(book, *fields, *map(hyp, hs)), 3)[1]
    solo = split(table, 4)[2]
    extra = [LT(j, suc(J)), LT(X, suc(Q)), rank(q, m0, j, X)]
    out = root_match(ctx, j, p, i, X, level, *map(hyp, extra), solo)
    return gens([*fs, j, p, i, X, level], intros([*hs, *extra], out))


if __name__ == '__main__':
    certify(prove)
