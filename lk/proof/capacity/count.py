"""Generate one direct proof that the count of an arbitrary oracle row exists,
is unique, starts at zero and satisfies its exact one-step recurrence."""
import sys
import write as W
from write import *
from arithmetic import pa, tri, lt_trans, add_lt
import blocks as bl
import cutoff as C
import digits as D
import places
import ranks


def exclude(f):
    return Fact(OR(f, -f), frozenset(), line('or', identity(f), f, -f))


def lookup(old, test, yes):
    # Recover the selected branch of (test & P) or (~test & Q).
    _, l, r = W.expr[old.f]
    p, q = hyp(l), hyp(r)
    if yes:
        ans = proj(p, 1)
        return cases(old, ans, absurd(test, proj(q, 0), ans.f))
    ans = proj(q, 1)
    return cases(old, absurd(proj(p, 0), test, ans.f), ans)


def leaf_proofs():
    x, y, a, d, B, T = bl.x, bl.y, bl.a, bl.d, bl.B, C.T
    flag = AND(C.test(a, V(131)), LT(suc(x), B))
    lx = hyp(LT(x, B))
    # Determinism of the capped successor.
    first, second = hyp(C.move(a, x, y)), hyp(C.move(a, x, d))

    def unique(yes):
        test = hyp(flag if yes else -flag)
        return trans(flip(lookup(first, test, yes)), lookup(second, test, yes))
    det = cases(exclude(flag), unique(True), unique(False))
    det = gen(a, bl.close_uniqueness(x, lx, y, hyp(LT(y, B)), d, hyp(LT(d, B)),
        intros([first.f, second.f], det)))
    assert det.f == bl.unique(C.move(a, x, y))
    # The padded computation is total even if the state hits its maximum.
    goal = Bex(y, B, C.pad(T))
    active = LT(a, T)

    def step(v, lt, hit):
        bit = C.inject(pair(hyp(flag if hit else -flag), refl(v)), C.move(a, x, v), hit)
        m = C.inject(pair(hyp(active), bit), sub(C.pad(T), y, v), True)
        return give(goal, v, lt, m)
    yes = cases(exclude(flag), step(suc(x), proj(hyp(flag), 1), True), step(x, lx, False))
    no = give(goal, x, lx, C.inject(pair(hyp(-active), refl(x)), sub(C.pad(T), y, x), False))
    tot = gens([a, x], intro(lx.f, cases(exclude(active), yes, no)))
    return tot, det


def setup(path, occupied=False):
    C.occupied = occupied
    ranks.init(path)
    C.setup()
    # Ascertain the three properties of the packed representation by arithmetic.
    frame = ranks.frame()

    def close(p):
        for lemma in frame:
            p = cut(lemma, p)
        return p
    initial, update, single = places.prove()
    assert [r.f for r in frame] == places.conditions()
    bl.initial, bl.write_at, bl.deterministic = map(close, [initial, update, single])
    bl.pred, bl.gt, bl.split_last, bl.zgt = D.pred, D.gt, D.last, D.zgt
    C.pred, C.gt, C.disc, C.single = D.pred, D.gt, D.DISC, bl.deterministic


def layers(depth):
    T, h, v, w = C.T, bl.h, bl.v, bl.w
    total, det = leaf_proofs()
    comp = C.base(det)
    P, Q, s = C.pad(T), C.pad(suc(T)), W.O
    prev = [bl.inner(G, bl.tag_for(1)) for G in [P, Q]]
    assert comp.f == C.statement(P, Q, s)
    for k in range(1, depth + 1):
        b = bl.tag_for(k)
        total = bl.prove_total(P, b, total)
        comp = C.next_layer(P, Q, b, s, comp)
        P, Q, s = bl.block(P, b), bl.block(Q, b), mul(h, s)
        assert comp.f == C.statement(P, Q, s) and total.f == bl.total(P)
        if k < depth:
            if k == 1:
                warm = list(W.identities)
            keep = [bl.inner(G, bl.tag_for(k + 1)) for G in [P, Q]]
            (bl.pred, bl.gt, bl.split_last, bl.zgt, C.disc,
             bl.initial, bl.write_at, bl.deterministic, total, comp, det) = checkpoint(
                [bl.pred, bl.gt, bl.split_last, bl.zgt, C.disc,
                 bl.initial, bl.write_at, bl.deterministic, total, comp, det], keep + prev + warm)
            C.pred, C.gt, C.single = bl.pred, bl.gt, bl.deterministic
            D.pred, D.gt, D.last, D.zgt, D.DISC = bl.pred, bl.gt, bl.split_last, bl.zgt, C.disc
            prev = keep
        if k <= 8 or k % 500 == 0:
            print(k, W.total_lines, len(W.expr), flush=True)
    return P, Q, s, total, comp, det


def root(P, Q, s, total, comp):
    # The old and new paths start at state zero in block zero.
    a, B, y, d, T, Z = bl.a, bl.B, bl.y, bl.d, C.T, W.Z
    pos = proj(hyp(ranks.S.dy(B)), 0)
    first = bl.instantiate(P, Z, Z, y)
    second = bl.instantiate(Q, Z, Z, d)
    ly, ld, p, q = map(hyp, [LT(y, B), LT(d, B), first, second])
    e0 = trans(pa(12, Z, s), pa(9, s))
    e1 = trans(pa(12, suc(Z), s), trans(D.lift(trans(pa(3, Z, W.O), pa(1, W.O)), lambda v: mul(s, v)), pa(10, s)))
    low = rw(flip(e0), lambda v: -LT(T, v), pa(5, T))
    initial = pair(C.inject(pair(low, refl(Z)), C.J0(mul(Z, s), Z, Z), True), intro(EQ(T, Z), refl(Z)))
    filled = inst(inst(inst(inst(at(comp, Z), Z, pos), y, ly), Z, pos), d, ld)
    last = rw(e1, lambda k: C.J(k, y, d), apply(filled, initial, p, q))
    # Totality for every cutoff.
    tot = gen(T, inst(at(total, Z), Z, pos))
    return first, second, tot, last


def finish_count(P, Q, s, total, comp, det):
    B, y, d, T, Z = bl.B, bl.y, bl.d, C.T, W.Z
    first, second, tot, last = root(P, Q, s, total, comp)
    ly, ld, p, q = map(hyp, [LT(y, B), LT(d, B), first, second])
    DT, gt, pred = C.disc, C.gt, C.pred
    relation, empty = split(last)
    # Any old output at cutoff zero is zero. Use existence of a new output.
    unconditional = get(at(tot, suc(T)), d, lambda lq, u: cut(lq, cut(u, empty)))
    zero = at(gen(T, gen(y, intros([ly.f, p.f], unconditional))), Z)
    l0 = use(inst(zero, y, ly), hyp(sub(first, T, Z)))
    l0 = use(l0, refl(Z))
    base0 = gen(y, intro(ly.f, intro(sub(first, T, Z), l0)))
    # Consecutive runs implement the capped transition.
    small = hyp(LT(T, s))
    _, same, stepcase = W.expr[relation.f]
    rel = proj(hyp(stepcase), 1)
    action = cases(relation, absurd(small, proj(hyp(same), 0), rel.f), rel)
    moving = gen(y, intro(ly.f, gen(d, intros([ld.f, p.f, q.f], action))))

    def step(v, lv, w, lw, f, g):
        return apply(inst(inst(moving, v, lv), w, lw), f, g)
    # Prefix uniqueness and the bound count(t) <= t. Only the latter needs IH.
    def close_two(f, g, goal):
        return gen(y, intro(ly.f, gen(d, intros([ld.f, f, g], goal))))

    def claim(t):
        both = AND(EQ(y, d), D.LE(y, t))
        return IF(LT(t, suc(s)), Ball(y, B, Ball(d, B, chain(sub(first, T, t),
            sub(sub(first, y, d), T, t), both))))
    f0, g0 = sub(first, T, Z), sub(sub(first, y, d), T, Z)
    v0 = use(inst(base0, y, ly), hyp(f0))
    w0 = use(inst(base0, d, ld), hyp(g0))
    bound = D.left(flip(v0), pa(15, Z))
    base = intro(LT(Z, suc(s)), close_two(f0, g0, pair(trans(v0, flip(w0)), bound)))
    r = V(132)
    fy = sub(second, d, y)

    def advance(lr, old):
        le = lt_trans(small, at(gt, s))
        ih = use(hyp(claim(T)), le)
        lim = proj(apply(inst(inst(ih, r, lr), r, lr), old, old), 1)
        first_move = step(r, lr, y, ly, old, hyp(fy))
        other_move = step(r, lr, d, ld, old, q)
        same = apply(inst(inst(inst(at(det, T), r, lr), y, ly), d, ld), first_move, other_move)
        # A capped step increases by at most one.
        upper = D.add_r(lim, W.O)

        def inc(hit):
            return D.left(proj(hit, 1), upper)

        def stay(miss):
            return D.left(proj(miss, 1), D.le_le(lim, D.weak_lt(at(gt, T))))
        return pair(same, C.either(first_move, inc, stay))
    proof = get(at(tot, T), r, advance)
    nxt = hyp(LT(suc(T), suc(s)))
    step_all = intro(nxt.f, cut(use(at(pred, T, s), nxt), close_two(fy, q.f, proof)))
    bounds = induction(T, claim(T), base, step_all)
    # For T+1<B, clipping is impossible. Return two elementary implications.
    fits = hyp(LT(suc(T), B))
    covers = use(at(bounds, T), lt_trans(small, at(gt, s)))
    lim = proj(apply(inst(inst(covers, y, ly), y, ly), p, p), 1)
    room = D.le_lt(D.add_r(lim, W.O), fits)
    bit = C.test(T, V(131))
    inc = lookup(action, pair(hyp(bit), room), True)
    _, l, r0 = W.expr[action.f]
    stay = cases(action, absurd(proj(proj(hyp(l), 0), 0), hyp(-bit), EQ(y, d)), proj(hyp(r0), 1))
    exact = pair(intro(bit, inc), intro(-bit, stay))
    full = gen(T, intros([small.f, fits.f], close_two(first, second, exact)))
    allclaims = pack(tot, base0, bounds, full)
    if C.occupied:
        return gen(V(131), allclaims), first

    return gens([bl.h, B, bl.U, bl.VV, V(131)], intros(ranks.conditions(), allclaims))


if __name__ == '__main__':
    depth = int(sys.argv[1])
    if depth < 1:
        raise ValueError('depth must be positive')
    sys.setrecursionlimit(10000 + 60 * depth)
    setup(sys.argv[2])
    P, Q, s, total, comp, det = layers(depth)
    p = finish_count(P, Q, s, total, comp, det)
    W.finish(p)
    print('done', W.total_lines, len(W.expr), flush=True)
