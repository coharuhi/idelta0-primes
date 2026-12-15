"""Count the masks in q^14 times a rank by its index. This needs no iteration over q bits."""
from source175 import *
from height import base_laws, floor_size
from domains import rank
from index_order import position
from number_masks import numbering
from precision import power


def prove():
    N, A0, q, m, J, Q, M, n, i = vv(950, 9)
    j, x, y = vv(959, 3)
    O, Z = W.O, W.Z
    C = floor_size(q)

    def loc(k, d):
        return position(A0, k, d)
    hs = [LT(Z, A0), *numbering(N, A0), *base_laws(q, m, J, Q), LE(M, mul(C, Q)), LE(mul(C, Q), N), loc(n, M), loc(i, q)]
    terms = list(map(hyp, hs))
    pa0, unit, total, once, step = terms[:5]
    lj, base, dq, top, zero, small, wide, point, letter = terms[5:]
    prod = law(previous('index_product'), N, A0, *terms[:5])
    order = proj(law(previous('index_order'), N, A0, *terms[:5]), 1)

    def join(x, k, px, t, h, pt, le):
        left = le_le(right(pa(12, t, x), D.factor(proj(proj(pt, 0), 0), x)), le)
        return law(prod, t, proj(pt, 0), x, under(left), k, split(px, 3)[1], h, split(pt, 3)[1], px, pt, le)

    def plus(k):
        return mul(k, i)
    # First build q^14 by fourteen pointwise multiplications.
    bound = le_le(right(pa(12, Q, C), D.factor(proj(proj(top, 0), 0), C)), wide)
    now = pack(Y.dy_one(), pa0, unit)
    now = rw(flip(eq(mul(Z, i), Z)), lambda k: loc(k, O), now)
    levels = [O] + [power(q, j) for j in range(1, 14)] + [C]
    bounds = [bound]
    for k in reversed(range(14)):
        p = right(eq(mul(q, levels[k]), levels[k + 1]), D.factor(proj(dq, 0), levels[k]))
        bounds.insert(0, le_le(p, bounds[0]))
    for k in range(14):
        d, e = levels[k:k + 2]
        same = eq(mul(d, q), e)
        both = join(d, plus(num(k)), now, q, i, letter, left(flip(same), bounds[k + 1]))
        total0 = add(plus(num(k)), i)
        updated = rw(same, lambda t: loc(total0, t), both)
        now = rw(eq(total0, plus(num(k + 1))), lambda a: loc(a, e), updated)

    def depth(j):
        return plus(add(num(14), j))

    def goal(j, x):
        return loc(depth(j), mul(C, x))

    def claim(j):
        return IF(LE(j, J), every([(x, suc(Q))], [rank(q, m, j, x)], goal(j, x)))
    lx = hyp(LT(x, suc(Q)))
    first = hyp(rank(q, m, Z, x))
    at1 = law(zero, x, lx, first)
    anchor = rw(eq(plus(num(14)), depth(Z)), lambda r: loc(r, C), now)
    at0 = trans(lift(at1, lambda z: mul(C, z)), pa(10, C))
    first0 = rw(flip(at0), lambda z: loc(depth(Z), z), anchor)
    begin = intro(LE(Z, J), intro_all([(x, suc(Q))], intro(first.f, first0)))
    more = hyp(LE(suc(j), J))
    source = hyp(rank(q, m, suc(j), x))
    previous_rank = law(previous('rank_step'), J, q, m, lj, base, dq, j, x, le_lt(more, lj), source)
    old = use(hyp(claim(j)), weak_lt(lt_le(at(D.gt, j), more)))

    def advance(ly, data):
        ey, ry = split(data)
        prior = law(old, y, lt_trans(ly, lx), ry)
        same = trans(eq(mul(mul(C, y), q), mul(C, mul(q, y))), lift(ey, lambda t: mul(C, t)))
        le = left(flip(same), le_le(P.scale(C, last_le(lx)), wide))
        value = join(mul(C, y), depth(j), prior, q, i, letter, le)
        total0 = add(depth(j), i)
        updated = rw(same, lambda t: loc(total0, t), value)
        return rw(eq(total0, depth(suc(j))), lambda k: loc(k, mul(C, x)), updated)
    step0 = intro(more.f, intro_all([(x, suc(Q))], intro(source.f, get(previous_rank, y, advance))))
    full = law(induction(j, claim(j), begin, step0), J, pa(15, J), Q, at(D.gt, Q), top)
    comp = law(order, mul(C, Q), under(wide), M, under(le_le(small, wide)), depth(J),
             split(full, 3)[1], n, split(point, 3)[1], full, point)
    wrong = hyp(LT(depth(J), n))
    conclusion = prove_by_contra(wrong.f, use(proj(comp, 1), wrong), small)
    return gens([N, A0, q, m, J, Q, M, n, i], intros(hs, conclusion))


if __name__ == '__main__':
    run(prove)
