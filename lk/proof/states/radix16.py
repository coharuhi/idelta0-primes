"""Induct over alphabets P=16^n using the fourth power of a dyadic. No logarithm is needed."""
from walk_link import *


def radix_property(p):
    return literal(218, [p], W.Z)


def powers16(D0, p):
    return [LT(W.Z, p), LE(mul(num(16), p), rep(D0, 2))]


def alphabet_step(D0, p):
    return [(p, suc(rep(D0, 2)))]


def prove():
    D0, p, i, d, r = vv(2939, 5)
    Z, O = W.Z, W.O
    B = num(16)
    W0 = rep(D0, 2)

    def f(d):
        return radix_property(rep(d, 2))
    empty = hyp(radix_property(O))
    more = hyp(every(alphabet_step(D0, p), powers16(D0, p), IF(radix_property(p), radix_property(mul(B, p)))))
    eq, _, _ = setup_normal()

    def inv(i):
        return every([(d, i)], [LE(d, D0), smooth.dy(d)], f(d))

    def wrap(i, proof):
        return intro_all([(d, i)], intros([LE(d, D0), smooth.dy(d)], proof))
    begin = wrap(Z, absurd(hyp(LT(d, Z)), pa(5, d), f(d)))
    dy = hyp(smooth.dy(d))
    le = hyp(LE(d, D0))
    ld = hyp(LT(d, suc(i)))
    pd = proj(dy, 0)

    def one(e):
        unit = trans(lift(flip(e), lambda y: rep(y, 2)), eq(rep(O, 2), O))
        return rw(flip(unit), radix_property, empty)

    def larger(lt):
        def read(lr, hit):
            dr = use(at(smooth.dy_half(), r), rw(flip(hit), smooth.dy, dy))
            pr = proj(dr, 0)
            lt0 = H(hit, D.L(pa(1, r), D.add_l(r, pr)))
            past = apply(inst(hyp(inv(i)), r, lt_le(lt0, D.from_succ(d, i, ld))), le_le(weak_lt(lt0), le), dr)
            short = growth_le(le_le(weak_lt(lt0), le), 2)
            match = combine(eq(mul(B, rep(r, 2)), rep(twice(r), 2)), lift(hit, lambda y: rep(y, 2)))
            prep = inst(more, rep(r, 2), D.bounded_succ(short))
            next0 = apply(prep, lt_le(pr, grow_le(pr, 2)), left(flip(match), growth_le(le, 2)), past)
            return rw(match, radix_property, next0)
        return get(smooth.is_even(dy, lt), r, read)
    step = wrap(suc(i), with_le(use(pa(7, d), pd), larger, one))
    out = at(induction(i, inv(i), begin, step), suc(D0))
    return gen(D0, intros([empty.f, more.f], out))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
