"""Choose the first blocked prefix and query its extension bit by bit (one word per query)."""
from common import *
import diagonal as G
import row as Q
import accept as T
import smooth as S
import least as M
import reuse


def init(path, canonical=False):
    global B, L, Z, O, c, i, u, v, p, k, a, b, r, w, y, z, c1, i1, u1, c2, i2, u2, d, e, f, prior, graph
    G.init(path, default if canonical else None)
    B, L, Z, O = Q.B, Q.L, Q.Z, Q.O
    c, i, u, v, p = Q.c, Q.i, Q.u, Q.v, Q.p
    k, a, b, r, w, y, z, c1, i1, u1, c2, i2, u2, d, e, f = map(V, range(490, 506))
    graph = Q.entry
    prior = G.update() if canonical else apply(at(reuse.copy('diagonal'), B, L), Q.b0, Q.leB, Q.dyL, T.func)


def default(row, k, w):
    # Total graph. Use the least related value, with zero for empty sets.
    n = V(510)
    F = lambda t: Q.raw(row, k, t)
    return OR(M.first(F, w, n), AND(EQ(w, W.Z), Ball(n, Q.B, -F(n))))


def total(graph):
    return Ball(c, B, Ball(i, suc(L), IF(S.dy(i), Bex(u, B, graph(c, i, u)))))


def default_proofs():
    lc, li, di = map(hyp, [LT(c, B), LT(i, suc(L)), S.dy(i)])

    def close(end):
        return intro_all([(c, B), (i, suc(L))], intro(di.f, end))
    F = lambda t: Q.raw(c, i, t)
    n = V(510)
    raw = Bex(u, B, F(u))
    goal = Bex(u, B, default(c, i, u))

    def inject(disj, first, proof):
        _, s, t = W.expr[disj]
        assert proof.f == (s if first else t)
        return Fact(disj, proof.ctx, line('or', line('w', proof.n, t if first else s), s, t))

    def found(yes):
        any_ = use(M.minimal(F, B, u, n), yes)
        return get(any_, y, lambda lt, hit: give(goal, y, lt, inject(default(c, i, y), True, hit)))

    def missing(no):
        # not exists u is already the right universal, up to renaming.
        all_ = gen(n, intro(LT(n, B), prove_by_contra(F(n), give(raw, n, hyp(LT(n, B)), hyp(F(n))), no)))
        return give(goal, Z, Q.pB, inject(default(c, i, Z), False, pair(refl(Z), all_)))
    exists = close(Q.by_cases(raw, found, missing))

    def handle(left, right):
        pu = default(c, i, u)
        pv = default(c, i, v)
        _, g, h = W.expr[pu]
        _, j, k0 = W.expr[pv]
        p0, p1 = split(hyp(g if left else h))
        q0, q1 = split(hyp(j if right else k0))
        if left and right:
            return M.equal(u, v, p0, q0, p1, q1)
        if left:
            return absurd(p0, inst(q1, u, hyp(LT(u, B))), EQ(u, v))
        if right:
            return absurd(q0, inst(p1, v, hyp(LT(v, B))), EQ(u, v))
        return trans(p0, flip(q0))

    def side(left):
        return cases(hyp(default(c, i, v)), handle(left, True), handle(left, False))
    eq = cases(hyp(default(c, i, u)), side(True), side(False))
    single = close(intro_all([(u, B), (v, B)], intros([default(c, i, u), default(c, i, v)], eq)))
    return exists, single


def has_word(row, idx):
    return Bex(u, B, Q.impossible(row, idx, u))


def bad_index(row, idx):
    return AND(S.dy(idx), has_word(row, idx))


def bad_row(row):
    return Bex(i, suc(L), bad_index(row, i))


def selected(row, idx, val):
    return conj(M.prior(bad_row, row, d), S.dy(idx), M.prior(lambda j: bad_index(row, j), idx, e),
                M.first(lambda s: Q.impossible(row, idx, s), val, f))


def select():
    return Bex(c, B, Bex(i, suc(L), Bex(u, B, selected(c, i, u))))


def value(row, idx, val, k, w):
    return AND(IF(EQ(k, idx), EQ(w, val)), IF(-EQ(k, idx), graph(row, k, w)))


def message(k, w):
    return Bex(c, B, Bex(i, suc(L), Bex(u, B, AND(selected(c, i, u), value(c, i, u, k, w)))))


def selection():
    assert prior.f == Bex(c, B, bad_row(c))
    pick_c = use(M.minimal(bad_row, B, c, d), prior)

    def row(lc, data):
        earlier, pc = split(data)
        pick_i = use(M.minimal(lambda t: bad_index(c1, t), suc(L), i, e), earlier)

        def slot(li, info):
            (pow_, bad), pi = split(proj(info, 0)), proj(info, 1)
            pick_w = use(M.minimal(lambda t: Q.impossible(c1, i1, t), B, u, f), bad)

            def word(lu, init):
                return intro_exists(select(), [(c1, lc), (i1, li), (u1, lu)], pack(pc, pow_, pi, init))
            return get(pick_w, u1, word)
        return get(pick_i, i1, slot)
    return get(pick_c, c1, row)


def from_selection(row, idx, val, lk, lw, chosen):
    pc, dy, pi, sig = split(chosen, 4)
    bad = proj(sig, 0)
    full = pair(dy, give(has_word(row, idx), val, lw, bad))
    return give(bad_row(row), idx, lk, full), full, bad, pc, pi, proj(sig, 1)


def comparison():
    three = [LT(c2, B), LT(i2, suc(L)), LT(u2, B)]
    all_ = [LT(c1, B), LT(i1, suc(L)), LT(u1, B), selected(c1, i1, u1), *three, selected(c2, i2, u2)]
    l1, m1, r1, ch1, l2, m2, r2, ch2 = map(hyp, all_)
    y1, z1, t1, p1, q1, s1 = from_selection(c1, i1, u1, m1, r1, ch1)
    y2, z2, t2, p2, q2, s2 = from_selection(c2, i2, u2, m2, r2, ch2)
    ce = M.equal(c1, c2, y1, y2, p1, p2)
    z2 = rw(flip(ce), lambda x: bad_index(x, i2), z2)
    q2 = rw(flip(ce), lambda x: M.prior(lambda k: bad_index(x, k), i2, e), q2)
    ie = M.equal(i1, i2, z1, z2, q1, q2)

    def aligned(make, val):
        val = rw(flip(ce), lambda x: make(x, i2), val)
        return rw(flip(ie), lambda x: make(c1, x), val)
    t2 = aligned(lambda x, y: Q.impossible(x, y, u2), t2)
    s2 = aligned(lambda x, y: M.prior(lambda z: Q.impossible(x, y, z), u2, f), s2)
    ue = M.equal(u1, u2, t1, t2, s1, s2)
    return gens([c1, i1, u1, c2, i2, u2], intros(all_, pack(ce, ie, ue)))


def specific(k0, x0, val0, sel, l1, m1, r1):
    return intro_exists(message(k0, x0), [(c1, l1), (i1, m1), (u1, r1)], pair(sel, val0))


def force(k0, x0, same, proof):
    eq = EQ(k0, i1)
    if same:
        return pair(intro(eq, refl(u1)), intro(-eq, absurd(proof, hyp(-eq), graph(c1, k0, x0))))
    return pair(intro(eq, absurd(proof, hyp(eq), EQ(x0, u1))),
                intro(-eq, hyp(graph(c1, k0, x0))))


def exists_message(chosen, decoder):
    lk, dk = map(hyp, [LT(k, suc(L)), S.dy(k)])
    goal = Bex(w, B, message(k, w))

    def select_(lc, li, lu, sel):
        def same(eq):
            return give(goal, u1, lu, specific(k, u1, force(k, u1, True, eq), sel, lc, li, lu))

        def other(ne):
            def got(lw, entry):
                out = cut(entry, force(k, w, False, ne))
                return give(goal, w, lw, specific(k, w, out, sel, lc, li, lu))
            return get(Q.getrow(decoder, c1, k, lc, lk, dk), w, got)
        return Q.by_cases(EQ(k, i1), same, other)
    return gen(k, intros([lk.f, dk.f], wrap_ex(chosen, [c1, i1, u1], select_)))


def single_message(same_selection):
    args = [LT(k, suc(L)), S.dy(k), LT(w, B), LT(r, B), message(k, w), message(k, r)]
    lk, dk, lw, lr, mw, mr = map(hyp, args)

    def first(lc, li, lu, init):
        sel, val = split(init)

        def second(lc_, li_, lu_, next_):
            sel2, val2 = split(next_)
            t = at(same_selection, c1, i1, u1, c2, i2, u2)
            matches = apply(t, lc, li, lu, sel, lc_, li_, lu_, sel2)
            ce, ie, ue = split(matches, 3)

            def same(eq):
                in2 = trans(eq, ie)
                a = use(proj(val, 0), eq)
                b = use(proj(val2, 0), in2)
                return combine(a, ue, flip(b))

            def other(ne):
                ne2 = rw(ie, lambda idx: -EQ(k, idx), ne)
                d1 = use(proj(val, 1), ne)
                d2 = use(proj(val2, 1), ne2)
                same_row = rw(flip(ce), lambda x: graph(x, k, r), d2)
                return Q.same(T.func, c1, k, lc, lk, dk, w, r, lw, lr, d1, same_row)
            return Q.by_cases(EQ(k, i1), same, other)
        return wrap_ex(mr, [c2, i2, u2], second)
    return gen(k, intros(args[:2], intro_all([(w, B), (r, B)], intros(args[4:], wrap_ex(mw, [c1, i1, u1], first)))))


def different(p):
    return Bex(k, suc(L), AND(S.dy(k), Bex(w, B, AND(message(k, w), -graph(p, k, w)))))


def avoids(chosen):
    lp = hyp(LT(p, B))

    def found(lc, li, lu, sel):
        di = split(sel, 4)[1]
        bad = proj(split(sel, 4)[3], 0)

        def must(k0, lk, dk, t, lt, m0):
            alt = Bex(w, B, AND(message(k0, w), -graph(p, k0, w)))
            g = graph(p, k0, t)
            proof = give(alt, t, lt, pair(m0, hyp(-g)))
            found = give(different(p), k0, lk, pair(dk, proof))
            return prove_by_contra(-g, found, hyp(-different(p)))
        at_i = specific(i1, u1, force(i1, u1, True, refl(i1)), sel, lc, li, lu)
        required = must(i1, li, di, u1, lu, at_i)
        j = Q.j
        lj, dj, lw, read = map(hyp, [LT(j, i1), S.dy(j), LT(Q.w, B), graph(c1, j, Q.w)])
        diff = neq(lj)
        item = cut(read, force(j, Q.w, False, diff))
        other = specific(j, Q.w, item, sel, lc, li, lu)
        earlier = must(j, lt_trans(lj, li), dj, Q.w, lw, other)
        saved = gen(j, intros([lj.f, dj.f], gen(Q.w, intros([lw.f, read.f], earlier))))
        hit = give(Q.replacement(c1, i1, u1), p, lp, pair(required, saved))
        return prove_by_contra(-different(p), hit, bad)
    return gen(p, intro(lp.f, wrap_ex(chosen, [c1, i1, u1], found)))


def neq(lt):
    x, y = D.data(lt)
    return prove_by_contra(EQ(x, y), D.L(hyp(EQ(x, y)), lt), pa(15, y))


def details(canonical):
    if canonical:
        tot, unique = default_proofs()
    else:
        tot, unique = hyp(total(graph)), T.func
    chosen = selection()
    claims = pack(exists_message(chosen, tot), single_message(comparison()), avoids(chosen))
    if canonical:
        claims = pack(tot, unique, cut(unique, claims))
    return claims


def theorem(canonical):
    args = Q.numeric() + ([] if canonical else [total(graph), Q.functional()])
    return gens([B, L], intros(args, details(canonical)))


if __name__ == "__main__":
    import sys
    canonical = sys.argv[1] == 'canonical'
    init(sys.argv[2], canonical)
    W.finish(theorem(canonical))
