"""Pay all the storage costs and construct the weight total."""
from cost import *
import span


def total_weight():
    # Use the same point-weight and summand alphabet as the balance proof.
    S.conditions = []
    S.notes = []
    S.tables = []
    S.limits = {}
    S.cap = V(500)
    A = Actual()
    r = C.rad
    i = V(605)
    w = Table('weight', 31, 1)
    A.source(w, twice(C.q))
    A.binder = lambda t: 7
    S.limits[i] = r
    mass = Scan('mass', i, [], w(i))
    src = at(A.totals[mass.table], r)
    return A.close([C.n], src)


def space(h, q, frame):
    b, u, m = frame
    base = span.frame(h, b, u, m)
    facts = list(map(hyp, base))
    ph = hyp(LT(W.Z, h))
    pq = hyp(LE(q, span.up(h, 11)))
    small = pq
    hB = lt_trans(facts[0], D.H(flip(facts[1]), at(D.gt, m)))
    upper, rb = ph, proj(facts[2], 0)
    steps = []
    square = reuse.copy('square')
    for j in range(20):
        if j == 17:
            for _ in range(6):
                small = prod_bound(small, small)
            long = small
        if j == 19:
            for _ in range(2):
                small = prod_bound(small, small)
            lim = le_lt(small, hB)
            size = span.up(q, 8)
            virtual = D.discard(size, b, lim)
            tall = le_lt(le_le(steps[17], steps[18]), hB)
            room = lt_le(D.mul_lt(tall, at(D.zgt, size)), D.times_l(rb, virtual))
        else:
            steps.append(D.factor(upper, D.data(upper)[1]))
            hB = span.sq_strict(hB, upper, rb)
            upper, rb = span.pos2(upper), span.pos2(rb)
        facts = split(apply(at(square, h, b, u, m), *facts), 4)
        m = add(mul(b, m), m)
        b, u = mul(b, b), mul(u, u)
    strict = lt_trans(le_lt(use(pa(7, h), ph), facts[0]), D.H(flip(facts[1]), at(D.gt, m)))
    guards = [pair(ph, facts[0]), pair(facts[1], strict), pair(at(D.zgt, size), facts[2]),
            pack(facts[3], long, room)]
    return [h, b, C.m, suc(size), u, m], guards, [*base, ph.f, pq.f]


def build():
    h, b, u, m = vs(460, 4)
    n, s, q, d, D0, w, bank = C.n, C.s, C.q, C.h, C.d, C.mean, C.bank
    total = total_weight()
    params, frame, req = space(h, q, [b, u, m])
    B = params[3]
    inputs = [*params, n, s, d, D0, w, bank]
    hs, pr = guards_of(at(gens(C.frame, at(reuse.copy('cost32'), *C.params)), *params))
    assert len(hs) == 23
    covered = {3 + i: v for i, v in enumerate(frame)}
    covered[8] = pa(15, C.m)
    covered[20] = at(D.gt, span.up(q, 8))
    for j, v in covered.items():
        assert v.f == hs[j], j
        pr = cut(v, pr)
    cmp = bounds(q, n, proj(hyp(hs[0]), 0))

    def lt_size(t):
        return le_lt(cmp(t, span.up(q, 8)), covered[20])
    proof = apply(at(gens(C.frame, at(total, *C.frame, n)), *params), *frame, lt_size(W.O), *map(hyp, hs[15:18]),
                cmp(C.rad, C.m), lt_size(mul(C.rad, twice(q))))
    need_mass = A(w, chain(hs[18], hs[19], hs[21]))

    def use_mass(lo, point):
        good = apply(at(hyp(need_mass), w), lo, point)
        return cut(lo, cut(point, cut(good, pr)))
    ans = get(proof, w, use_mass)
    final = hs[:3] + req + [hs[7], *hs[9:18], need_mass, hs[22]]
    return gens([h, b, u, m, n, s, d, D0, bank], intros(final, ans))


if __name__ == '__main__':
    C.init0(sys.argv[1], 5)
    W.finish(build())
