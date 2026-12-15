"""Pay the column comparison by a partial injection except for singleton columns."""
from mass_transfer import *


def assign(j, i, x):
    return literal(225, [j, i], x)


def pairs0(m, n):
    j = V(2662)
    i, w, x, r, s, k = V(503), V(504), V(505), V(471), V(472), V(514)
    unique = every([(r, m), (s, m)], [incidence(r, j), incidence(s, j)], EQ(r, s))
    fiber = every([(i, m), (r, m), (s, m)], [assign(j, i, r), assign(j, i, s)], EQ(r, s))
    cover = every([(x, m)], [incidence(x, j)], Bex(k, m, AND(incidence2(k, j), assign(j, k, x))))
    return every([(j, n)], [], AND(IF(extra(j), unique), IF(-extra(j), AND(fiber, cover))))


def prove():
    m, n = vv(2676, 2)
    i, w, x, r, s, k = V(503), V(504), V(505), V(471), V(472), V(514)
    j, u, v = vv(2662, 3)
    O, Z = W.O, W.Z
    hs = frame_mass(m, n)
    head, tail = mass_tests(m, n)
    split0 = hyp(pairs0(m, n))
    idx = [(j, n), (u, CT.bound(m)), (v, CT.bound(m))]
    lj, lu, lv = [a for _, a in slots0(idx)]
    left, right = split(inst(split0, j, lj))
    yes, no = hyp(extra(j)), hyp(-extra(j))

    def f(x):
        return incidence(x, j)

    def g(x):
        return incidence2(x, j)

    def link(i, x):
        return assign(j, i, x)
    src, tar = map(hyp, [col(m, incidence, m, j, u), col(m, incidence2, m, j, v)])

    def small(A, unique):
        # Reuse the checked singleton count with its own local variable names.
        obj = CT.Count(m, A)
        return CT.at_most_one(m, obj, unique)
    cap = small(f, use(left, yes))
    bound = use(inst(cap, u, lu), src)
    first = intro(yes.f, le_le(bound, subleft(v, O)))
    match, covered = split(use(right, no))
    li = hyp(LT(i, m))
    subset = small(lambda x: link(i, x), inst(match, i, li))
    limited = intro_all([(i, m)], intro(g(i), intro_all([(w, CT.bound(m))], inst(subset, w, hyp(LT(w, CT.bound(m)))))))
    rule = AC.apply_bound(m, m, O, f, g, link)
    compare = split(apply(rule, limited, covered), 3)[2]
    less = apply(many(compare, (u, lu), (v, lv)), src, tar)
    last = intro(no.f, D.right(combine(smooth.one_l(v), flip(pa(1, v))), less))
    out = intro_all(idx, intros([src.f, tar.f], pair(first, last)))
    assert out.f == tail
    claim = apply(at(reuse.copy('mass_transfer'), *AC.frm, m, n), *map(hyp, hs), hyp(head), out)
    return gens([*AC.frm, m, n], intros([*hs, head, split0.f], claim))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
