"""Use the old height bound to eliminate wrap, also at the largest mask."""
from block_index import *
from pairednodes import locate
from raised import grow_dy
from height import base_laws, floor_size
from lift_budget import lift_size
import inst as expand


def numbering(N, A0, at0=R):
    d, k, j = vv(2142, 3)
    return [at0(W.Z, W.O), every([(d, suc(N))], [dy(d)], Bex(k, A0, at0(k, d))),
        every([(d, suc(N)), (k, A0), (j, A0)], [at0(k, d), at0(j, d)], EQ(k, j)),
        every([(d, N), (k, A0)], [dy(d), at0(k, d)], AND(LT(suc(k), A0), at0(suc(k), twice(d))))]


def prove(block):
    q, s, J, Q, K, n, D0, m, T, h = fields = vv(2145, 10)
    Z, O = W.Z, W.O
    A0, N = rep(q, 3), lift_size(Q, floor_size(q))
    hs = [*base_laws(q, s, J, Q), LE(num(16), q), LT(A0, m), *block_hs(K, n, D0, m, T, h)]
    ground = list(map(hyp, hs))
    space = ground[6]
    first, step, same0 = split(law(block, *fields[4:], *ground[7:]), 3)

    def loc(d, k):
        return location(*fields[4:], d, k)

    def claim(d, k):
        return IF(LT(k, m), loc(d, k))

    def edit(x, v):
        tag, args = locate(x)
        if tag == 178:
            return claim(args[0], v)
        return R(x, v)
    d, k, j = vv(2142, 3)
    t, r = vv(1146, 2)
    old = hyp(claim(t, r))
    ok = hyp(LT(suc(r), m))
    up = law(step, t, r, ok, use(old, lt_trans(at(D.gt, r), ok)))
    rule = gens([t, r], intros([dy(t), old.f, ok.f], up))
    bound = law(expand.copy('lift_height', edit), q, s, J, Q, *ground[:6], intro(LT(Z, m), first), rule)
    dd = hyp(dy(d))
    ld = hyp(LT(d, suc(N)))

    def seen(d):
        return Bex(k, A0, loc(d, k))

    def inside(l):
        return lt_trans(l, space)

    def read(lj, p):
        return give(seen(d), j, lj, use(p, inside(lj)))
    total = intro_all([(d, suc(N))], intro(dd.f, get(law(bound, d, ld, dd), j, read)))
    lk, lj, p, v = map(hyp, [LT(k, A0), LT(j, A0), loc(d, k), loc(d, j)])
    once = law(same0, d, k, j, inside(lk), inside(lj), p, v)
    single = intro_all([(d, suc(N)), (k, A0), (j, A0)], intros([p.f, v.f], once))
    small = hyp(LT(d, N))
    dyq = ground[2]
    prod = Y.products()
    two = grow_dy(prod, dyq, 1)
    three = mult(prod, dyq, two)
    dc = mult(prod, two, grow_dy(prod, three, 2))
    dq = proj(ground[3], 0)
    dn = mult(prod, mult(prod, dc, dq), grow_dy(prod, dq, 16))
    size = spacing(d, N, dd, dn, small)
    short = le_lt(D.discard(k, A0, lk), space)
    next0 = law(step, d, k, short, p)

    def join0(lj, v):
        match = law(same0, twice(d), j, suc(k), inside(lj), short, v, next0)
        return pair(L(match, lj), next0)
    value = get(law(total, twice(d), under(size), dbl(d, dd)), j, join0)
    advance = intro_all([(d, N), (k, A0)], intros([dd.f, p.f], value))
    out = [first, total, single, advance]
    assert [f.f for f in out] == numbering(N, A0, lambda k, d: loc(d, k))
    return gens(fields, intros(hs, pack(*out)))


if __name__ == '__main__':
    certify(prove)
