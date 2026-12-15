"""One truth-table induction and one accepting diagonal."""
from common import *
import row as Q
import accept as T
import smooth as S


def init(path, decoder=None):
    global B, L, Z, O, two, p, x, a, k, leaf, link0, link1, join
    T.init(path, decoder)
    B, L, Z, O, two = T.B, T.L, T.Z, T.O, T.two
    p, x, a, k = map(V, range(460, 464))
    leaf = T.base()
    link0 = T.recurrence(True)
    link1 = T.recurrence(False)
    join = Q.pair_rows(T.pr)


def target(x):
    return -T.accept(L, x, x)


def desired(r, b, s):
    return Ball(x, B, IF(T.region(r, b, x), T.agree(T.accept(r, s, x), target(x))))


def represented(r, b):
    return Bex(a, B, desired(r, b, a))


def universal(r):
    return Ball(p, B, represented(r, p))


def agree_chain(h, g):
    y, w = -W.expr[-h.f][1], -W.expr[-g.f][2]
    first = hyp(-W.expr[y][1])
    last = hyp(-W.expr[w][1])
    return pair(intro(first.f, use(proj(g, 0), use(proj(h, 0), first))),
                intro(last.f, use(proj(h, 1), use(proj(g, 1), last))))


def leaf_case():
    # A singleton block tests the complement of acceptance on its own index.
    lx = hyp(LT(x, B))
    loc = hyp(T.region(O, p, x))
    lo, hi = split(loc)
    px = D.anti(left(S.one_l(p), lo), D.from_succ(x, p, H(S.one_l(suc(p)), hi)))

    def choose_state(b, pb, yes, val):
        truth = rw(px, lambda u: target(u) if yes else -target(u), val)
        test = EQ(b, Z)
        if yes:
            link = pair(intro(test, truth), intro(target(x), refl(Z)))
        else:
            eq = hyp(test)
            link = pair(intro(test, reject(H(eq, pa(6)), target(x))),
                      intro(target(x), absurd(hyp(target(x)), truth, test)))
        both = agree_chain(inst(at(leaf, x), b, pb), link)
        return give(represented(O, p), b, pb, gen(x, intros([lx.f, loc.f], both)))
    ans = Q.by_cases(target(p), lambda t: choose_state(Z, Q.pB, True, t),
                     lambda t: choose_state(O, Q.b0, False, t))
    return gen(p, intro(LT(p, B), ans))


def child_cover(k, dk, all_, y):
    def outside(le):
        lx, rx = hyp(LT(x, B)), hyp(T.region(k, y, x))
        small = le_lt(le_le(D.factor(proj(dk, 0), y), proj(rx, 0)), lx)
        out = absurd(small, le, T.agree(T.accept(k, Z, x), target(x)))
        return give(represented(k, y), Z, Q.pB, gen(x, intros([lx.f, rx.f], out)))
    return Q.by_cases(LT(y, B), lambda t: inst(all_, y, t), outside)


def subinterval(k, p, x, dk, loc, is_left, side):
    # The predicate bit(k,x) tests the low half of the 2k-block.
    lo, hi = split(loc)
    d = twice(k)
    eq = trans(pa(14, k, p, p), flip(distribute_right(k, k, p)))
    mid = combine(D.succmul(k, twice(p)), lift(eq, lambda t: add(t, k)))
    if is_left:
        bound = le_lt(le_le(D.factor(twice_pos(proj(dk, 0)), p), lo), at(D.gt, x))
        bit = give(T.bit(k, x), p, bound, pair(loc, side))
        return pair(left(flip(eq), lo), H(flip(mid), side)), bit
    top = combine(D.succmul(k, suc(twice(p))), lift(mid, lambda t: add(t, k)),
                 pa(2, mul(d, p), k, k), flip(D.succmul(d, p)))
    z = V(468)

    def contradict(_, body):
        here, first = split(body)
        same = D.compare(twice_pos(proj(dk, 0)), z, p, *split(here), lo, hi)
        return rw(same, lambda t: T.low(k, t, x), first)
    bit = prove_by_contra(T.bit(k, x), get(hyp(T.bit(k, x)), z, contradict), side)
    return pair(left(flip(mid), side), H(flip(top), hi)), bit


def merge(r, dr, lr, subtree):
    # Pair two representing rows. A child beyond the domain can be arbitrary.
    l, u, c = V(470), V(471), V(472)

    def first(ll, low):
        def second(lu, high):
            def parent(lc, both):
                lx, loc = hyp(LT(x, B)), hyp(T.region(twice(r), p, x))

                def cover(side, yes):
                    region, flag = subinterval(r, p, x, dr, loc, yes, side)
                    table, child, child_lt, link, entry = (low, l, ll, link0, proj(both, 0)) if yes else (high, u, lu, link1, proj(both, 1))
                    prev = use(inst(table, x, lx), region)
                    step = apply(at(link, r, x, c, child), dr, lr, lc, child_lt, flag, entry)
                    return agree_chain(step, prev)
                rule = Q.by_cases(T.low(r, p, x), lambda t: cover(t, True), lambda t: cover(t, False))
                table = gen(x, intros([lx.f, loc.f], rule))
                return give(represented(twice(r), p), c, lc, table)
            return get(Q.many(join, (l, ll), (u, lu)), c, parent)
        return get(child_cover(r, dr, subtree, suc(twice(p))), u, second)
    both = get(child_cover(r, dr, subtree, twice(p)), l, first)
    return gen(p, intro(LT(p, B), both))


def realize():
    # Strong induction on the width. Every dyadic block of that width
    # can realize the restriction of the same diagonal predicate.
    j, y = map(V, range(473, 475))

    def I(w):
        return Ball(k, w, chain(LT(k, suc(L)), S.dy(k), universal(k)))

    def wrap(end, out):
        return gen(k, intros([LT(k, end), LT(k, suc(L)), S.dy(k)], out))
    start = wrap(Z, absurd(hyp(LT(k, Z)), pa(5, k), universal(k)))
    ih = hyp(I(j))
    lk, dk = map(hyp, [LT(k, suc(L)), S.dy(k)])
    one = leaf_case()

    def exactly(eq):
        def big(gt):
            def half(_, e):
                dy = use(at(Q.half, y), rw(flip(e), S.dy, dk))
                lt = H(e, add_pos_left(y, proj(dy, 0)))
                smaller = apply(inst(ih, y, H(eq, lt)), lt_trans(lt, lk), dy)
                joined = merge(y, dy, D.L(flip(e), lk), smaller)
                return rw(e, universal, joined)
            return get(S.is_even(dk, gt), y, half)
        return with_le(use(pa(7, k), proj(dk, 0)), big, lambda e: rw(e, universal, one))
    prev = apply(inst(ih, k, hyp(LT(k, j))), lk, dk)
    step = cases(use(at(D.last, k, j), hyp(LT(k, suc(j)))), prev, exactly(hyp(EQ(k, j))))
    done = induction(j, I(j), start, wrap(suc(j), step))
    return apply(inst(at(done, suc(L)), L, at(D.gt, L)), at(D.gt, L), Q.dyL)


def diagonal():
    # Evaluate the representing root at itself. No total-run lemma.
    region0 = inst(realize(), Z, Q.pB)

    def root(la, body):
        zero = left(flip(pa(9, L)), pa(5, a))
        top = H(flip(combine(lift(S.zero_l(O), lambda s: mul(L, s)), pa(10, L))), lt_le(la, Q.leB))
        links = use(inst(body, a, la), pair(zero, top))
        pred = T.accept(L, a, a)
        yes = use(proj(links, 0), hyp(pred))
        no = use(proj(links, 1), hyp(-pred))
        return cases(Q.exclude(pred), absurd(yes, hyp(pred), Q.missed()), absurd(no, hyp(-pred), Q.missed()))
    return get(region0, a, root)


def update():
    # Discharge closure by double negation.
    denied = cut(Q.full(), diagonal())
    return prove_by_contra(-Q.missed(), denied, hyp(-Q.missed()))


def theorem():
    return gens([B, L], intros(Q.numeric() + [T.func.f], update()))


if __name__ == "__main__":
    import sys
    init(sys.argv[1])
    W.finish(theorem())
