"""All shorter ranks fit in the original address space at any smaller dyadic radix."""
from common import *
import ranks as A
import smooth as S


def init(path):
    global Z, O, h, B, m, U, Q, M, product, dq, pm, eqn, big, prior, smaller
    A.init(path)
    Z, O, h, B, m, U = W.Z, W.O, A.h, A.B, A.m, A.U
    Q, M = V(1740), V(1741)
    product = S.products()
    prior = A.predecessor(True)
    dq = hyp(S.dy(Q))
    pm = proj(dq, 0)
    eqn = hyp(EQ(Q, suc(M)))
    big = hyp(LT(O, Q))
    smaller = hyp(LE(Q, B))


def at_new(i, x):
    return sub(sub(A.rank(i, x), B, Q), m, M)


def find(i, x):
    return Bex(V(282), suc(x), at_new(i, V(282)))


def initial():
    l, r = V(280), V(281)
    tag = trans(pa(1, O), flip(trans(lift(pa(9, Q), lambda t: add(O, t)), pa(1, O))))
    val = flip(trans(pa(1, mul(M, Z)), pa(9, M)))
    rem = give(Bex(r, suc(O), EQ(Z, add(mul(M, r), Z))), Z, at(D.zgt, O), val)
    part = AND(EQ(add(O, l), add(O, mul(Q, l))), Bex(r, suc(O), EQ(l, add(mul(M, r), Z))))
    return pair(S.dy_one(), give(Bex(l, suc(O), part), Z, at(D.zgt, O), pair(tag, rem)))


def advance():
    i, z, l, r = map(V, range(375, 379))
    here = hyp(at_new(i, z))
    dy, tags = split(here)
    dest = mul(Q, z)
    dn = use(at(use(at(product, Q), dq), z), dy)

    def tagged(ll, info):
        eq, witness = split(info)
        lz = D.from_succ(l, z, ll)
        bound = left(S.prod2(z), D.times_r(D.discard(O, Q, big), proj(dy, 0)))
        low = D.bounded_succ(le_le(plus_bounds(pa(15, z), lz), bound))
        ql = mul(Q, l)
        # New tag l'=z+l. Its residue is i+1, with quotient l+r.
        value = combine(lift(eq, lambda v: add(dest, v)), flip(pa(2, dest, O, ql)),
                      lift(pa(3, dest, O), lambda v: add(v, ql)), pa(2, O, dest, ql),
                      lift(flip(pa(14, Q, z, l)), lambda v: add(O, v)))

        def got(lr, f):
            ml, mr = mul(M, l), mul(M, r)
            val1 = combine(eq, pa(3, O, ql), lift(eqn, lambda t: suc(mul(t, l))),
                 lift(distribute_right(M, O, l), suc), lift(S.one_l(l), lambda t: suc(add(ml, t))),
                 lift(f, lambda t: suc(add(ml, t))), lift(flip(pa(2, ml, mr, i)), suc),
                 pa(2, add(ml, mr), i, O), lift(flip(pa(14, M, l, r)), lambda t: add(t, suc(i))))
            size = D.bounded_succ(le_le(plus_bounds(lz, D.from_succ(r, z, lr)), bound))
            target = at_new(suc(i), dest)
            tag_goal = -W.expr[-target][2]
            rem_goal = Bex(V(281), suc(dest), EQ(add(z, l), add(mul(M, V(281)), suc(i))))
            return give(tag_goal, add(z, l), low, pair(value, give(rem_goal, add(l, r), size, val1)))
        return get(witness, r, got)
    return gens([i, z], intro(here.f, pair(dn, get(tags, l, tagged))))


def transfer():
    i, x, t, y = map(V, range(380, 384))

    def I(w):
        return IF(LT(w, m), Ball(x, suc(U), IF(A.rank(w, x), find(w, x))))
    lx = hyp(LT(x, suc(U)))

    def wrap(w, result):
        return intro(LT(w, m), gen(x, intros([lx.f, A.rank(w, x)], result)))
    px = proj(proj(hyp(A.rank(Z, x)), 0), 0)
    le = use(pa(7, x), px)
    start = wrap(Z, give(find(Z, x), O, D.bounded_succ(le), initial()))
    fits = hyp(LT(suc(i), m))
    ih = use(hyp(I(i)), lt_trans(at(D.gt, i), fits))
    desc = apply(at(prior, i, x), fits, hyp(A.rank(suc(i), x)))
    step_lemma = advance()

    def before(lt, info):
        prod, rank = split(info)
        child = use(inst(ih, t, lt_trans(lt, lx)), rank)

        def after(ly, prev):
            value = use(at(step_lemma, i, y), prev)
            # Q*y <= B*y <= B*t = x.
            enough = right(prod, le_le(D.times_r(smaller, proj(proj(prev, 0), 0)),
                                     D.times_l(A.pB, D.from_succ(y, t, ly))))
            return give(find(suc(i), x), mul(Q, y), D.bounded_succ(enough), value)
        return get(child, y, after)
    full = induction(i, I(i), start, wrap(suc(i), get(desc, t, before)))
    return full


def theorem():
    all_ = transfer()
    d, x, t, y = map(V, range(1742, 1746))
    prefix = use(at(A.prefix(A.predecessor()), h), A.smaller)
    ld = hyp(LT(d, suc(h)))
    step = use(at(all_, d), le_lt(D.from_succ(d, h, ld), A.smaller))

    def found(lx, rx):
        def subrank(lt, rt):
            small = lt_le(lt, D.add_r(D.from_succ(x, U, lx), O))

            def final(ly, ry):
                return give(find(d, U), y, lt_le(ly, D.add_r(D.from_succ(t, U, small), O)), ry)
            return get(use(inst(step, t, small), rt), y, final)
        return get(inst(use(inst(prefix, x, lx), rx), d, ld), t, subrank)
    result = gen(d, intro(ld.f, get(A.endpoint, x, found)))
    start = give(find(Z, O), O, at(D.gt, O), initial())
    parts = pair(start, intros([eqn.f, big.f, smaller.f, dq.f], result))
    return gens([h, B, U, m], intros(A.conditions(), gens([Q, M], parts)))


if __name__ == "__main__":
    import sys
    init(sys.argv[1])
    W.finish(theorem())
