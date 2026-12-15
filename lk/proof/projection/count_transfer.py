"""Equivalent predicates have the very same count. A constant predicate counts all or none."""
from distributions import *


def prove():
    n = AC.N
    i, j, k, l = V(471), V(657), V(658), V(659)
    pos = hyp(LT(i, n))
    hi = hyp(LT(k, bound(n)))
    value = hyp(count(n, yes, k))
    sub = facts(n, yes, other)
    rev = facts(n, other, yes)
    match = hyp(Ball(i, n, AND(IF(yes(i), other(i)), IF(other(i), yes(i)))))
    a, b = split(inst(match, i, pos))

    def relation(h, g):
        return use(h[4], intro_all([(i, n)], g))
    forward, back = relation(sub, a), relation(rev, b)

    def take(ll, hit):
        small = apply(many(forward, (k, hi), (l, ll)), value, hit)
        large = apply(many(back, (l, ll), (k, hi)), hit, value)
        return rw(D.anti(large, small), lambda t: count(n, other, t), hit)

    def at0(p):
        return intro_all([(k, bound(n))], intro(value.f, p))
    transfer = intro(match.f, at0(get(rev[0], l, take)))
    all0 = hyp(Ball(i, n, yes(i)))
    none = hyp(Ball(i, n, -yes(i)))
    full0 = facts(n, full, yes)
    g = intro(full(i), inst(all0, i, pos))
    lower = relation(full0, g)

    def total(ll, hit):
        exact = use(inst(count_all(n), l, ll), hit)
        ge = left(exact, apply(many(lower, (l, ll), (k, hi)), hit, value))
        return D.anti(right(pa(10, n), D.from_succ(k, mul(n, AC.O), hi)), ge)
    empty = use(inst(use(sub[2], none), k, hi), value)
    result = pack(transfer, intro(all0.f, at0(get(full0[0], l, total))), intro(none.f, at0(empty)))
    return gens([*AC.frm, n], intros(frame0([n]), result))


if __name__ == '__main__':
    setup_state(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
