"""Initial, successor and terminal levels with the denominator and padding of S383."""
from interval_terms import *


def prove(book, main, forests):
    setup_arrays()
    fields, ctx, fs = base_keys()
    h, b, Q, J, r, aux = ctx
    q, m0, C, s, f = coords(ctx)
    L = rep(Q, 16)
    j, i, p = vv(931, 3)
    Y, a, w = V(1480), V(1319), V(3402)
    hs = outer_hs(*fields)
    given = list(map(hyp, hs))
    ready = hyp(ready_formula(ctx))
    section = hyp(statement('drift_closed'))
    rank0, table, payment = split(law(book, *fields, *given), 3)
    start, available, solo, advance = split(table, 4)
    one = use(pa(7, Q), proj(proj(rank0, 0), 0))

    def tree(j, p, i, level, N, span):
        return block_formula(parent(ctx, j, p, level, i, N), N, s, f, lambda y: first_pred(ctx, j, p, i, span, y))

    def node(k, p, i, X, lx, lk, rk):
        return law(main, *fs, k, p, i, X, *given, ready, lk, lx, rk)
    _, (test0, test1, test2) = obligations(s)

    def base(i):
        return node(W.Z, p, i, W.O, under(one), at(D.zgt, J), start)

    def single(i, level, span, data):
        return rw(pa(10, C), lambda N: tree(W.Z, p, i, level, N, span), data)
    first_parent = law(proj(base(i), 1), W.Z, at(D.zgt, J), W.O, under(one), start)
    whole = single(i, suc(W.Z), mul(r, W.O), first_parent)
    addr = add(mul(r, i), a)
    child = single(addr, W.Z, W.O, proj(base(addr), 0))
    idx = [(i, Q), (p, L)]
    scope, expected = body(test0, idx, 1)
    group = pair(whole, intro_all([(a, r)], child))
    distinguish(group.f, expected)
    first = intro_all(idx, intros(scope, group))
    target = law(proj(node(J, W.Z, W.Z, Q, at(D.gt, Q), at(D.gt, J), rank0), 1), J, at(D.gt, J), Q, at(D.gt, Q), rank0)
    last = rw(pa(12, r, Q), lambda z: tree(J, W.Z, W.Z, suc(J), mul(C, Q), z), target)
    distinguish(last.f, test2)
    idx = [(j, J), (i, Q), (p, L)]
    scope, branch = body(test1, idx, 1)
    clauses, target = body(branch, [(Y, suc(Q))], 2)
    rank1, small = map(hyp, clauses)
    lj, ly = hyp(LT(j, J)), hyp(LT(Y, suc(Q)))
    x = mul(q, Y)
    k = suc(j)
    lk = add_lt(lj, W.O)
    rx = proj(law(advance, j, lj, Y, ly, rank1), 1)

    def next0(i):
        return proj(node(k, p, i, x, under(small), lk, rx), 1)
    parent0 = law(next0(i), k, lk, x, under(small), rx)
    exact = combine(flip(pa(11, r, q, Y)), lift(pa(12, r, q), lambda z: mul(z, Y)), pa(11, q, r, Y))
    mid_parent = rw(exact, lambda z: tree(k, p, i, suc(k), mul(C, x), z), parent0)
    child = law(next0(add(mul(q, i), a)), j, lt_trans(lj, at(D.gt, J)), Y, ly, rank1)
    pass0 = law(forests, section, *fs, j, p, add(mul(q, i), w), Y, *given, ready, lj, ly, rank1)
    levels = pack(mid_parent, intro_all([(a, q)], child), intro_all([(w, q)], pass0))
    distinguish(levels.f, target)
    internal = intro_all(idx, intros(scope, intro_all([(Y, suc(Q))], intros(clauses, levels))))
    all0 = pack(first, internal, last)
    distinguish(all0.f, conj(test0, test1, test2))

    def assembled(s):
        return conj(*obligations(s)[1])
    final = rw(split(payment, 5)[-1], assembled, all0)
    return intro(section.f, gens(fs, intros([*hs, ready.f], final)))


if __name__ == '__main__':
    certify(prove)
