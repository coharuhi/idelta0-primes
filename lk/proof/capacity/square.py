"""Preserve width when both the radix and address space are squared."""
from common import *
import ranks as A
import smooth as S
import reuse


def sq(x):
    return mul(x, x)


def init(path):
    global Z, O, h, B, m, U, Q, M, product, dq, pm, wide, eqn, big, low, old, prior
    A.init(path)
    Z, O, h, B, m, U = W.Z, W.O, A.h, A.B, A.m, A.U
    Q, M = sq(B), add(mul(B, m), m)
    product = reuse.copy('product')
    prior = A.predecessor(True)
    dq = use(at(use(at(product, B), A.powB), B), A.powB)
    pm = proj(dq, 0)
    eqn = combine(lift(A.base, lambda t: mul(B, t)), D.succmul(B, m),
                lift(A.base, lambda t: add(mul(B, m), t)), flip(pa(2, mul(B, m), m, O)))
    low = right(pa(3, m, mul(B, m)), D.in_sum(m, mul(B, m)))
    wide = lt_le(A.smaller, low)
    big = H(flip(eqn), L(S.zero_l(O), add_lt(le_lt(pa(5, h), wide), O)))


def recode(f):
    # Simultaneous substitution through fresh placeholders.
    p, r = V(370), V(371)
    return sub(sub(sub(sub(f, B, p), m, r), p, Q), r, M)


def at_new(i, x):
    # x may itself contain B,m.
    return sub(recode(A.rank(i, V(374))), V(374), x)


def find(i, x):
    return Bex(V(282), suc(sq(x)), at_new(i, V(282)))


def present(i, x):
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
    le = le_le(use(pa(7, x), px), D.factor(px, x))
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
            # Q*y <= B^2*t^2 = (B*t)^2 = x^2.
            change = combine(pa(11, B, B, sq(t)), lift(flip(pa(11, B, t, t)), lambda v: mul(B, v)),
                lift(pa(12, mul(B, t), t), lambda v: mul(B, v)),
                flip(pa(11, B, t, mul(B, t))), lift(prod, sq))
            enough = right(change, D.times_l(pm, D.from_succ(y, sq(t), ly)))
            return give(find(suc(i), x), mul(Q, y), D.bounded_succ(enough), value)
        return get(child, y, after)
    full = induction(i, I(i), start, wrap(suc(i), get(desc, t, before)))
    at_h = use(at(full, h), A.smaller)
    return at_h


def theorem():
    all_ = transfer()
    # Existing endpoint x<=U. Enlarge x^2 to U^2.
    x, y = map(V, range(385, 387))

    def found(lx, rx):
        def final(ly, ry):
            pos = proj(proj(rx, 0), 0)
            up = D.from_succ(x, U, lx)
            ge = le_le(D.times_l(pos, up), D.times_r(up, lt_le(pos, up)))
            fits = D.bounded_succ(le_le(D.from_succ(y, sq(x), ly), ge))
            return give(present(h, sq(U)), y, fits, ry)
        return get(use(inst(all_, x, lx), rx), y, final)
    return gens([h, B, U, m], intros(A.conditions(), pack(wide, eqn, dq, get(A.endpoint, x, found))))


if __name__ == "__main__":
    import sys
    init(sys.argv[1])
    W.finish(theorem())
