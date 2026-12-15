"""Image of an aligned interval under a fixed map, with arbitrary many-valued pigeon relation."""
from height import *
from advance_rank import balance


def endpoint(x, z):
    return R(sums.address(184, [x]), z)


def image0(P, b, w, i, z):
    x, y = vv(1370, 2)
    return Bex(x, twice(b), Bex(y, b, conj(R(x, y), LE(mul(w, i), y), LT(y, mul(w, suc(i))), P(x, z))))


def singleton(b, i):
    x, y = vv(142, 2)
    return IF(LT(i, b), every([(x, twice(b)), (y, twice(b))], [R(x, i), R(y, i)], EQ(x, y)))


def respects(P, b, N):
    x, u, v = vv(1372, 3)
    return every([(x, twice(b)), (u, N), (v, N)], [P(x, u), P(x, v)], EQ(u, v))


def top_tests(P, b, W0):
    x, y = V(142), V(144)
    return [Ball(x, twice(b), P(x, x)), Ball(x, twice(b), Bex(y, W0, AND(LT(y, b), R(x, y))))]


def prove():
    b, N, i, n, p = vv(1375, 5)
    x, y, x1, y1, h, z, c, u, r, d = vv(1380, 10)
    Z, O = W.Z, W.O
    eq, adj, derive = setup_normal()

    def event(w, i, z):
        return image0(endpoint, b, w, i, z)
    a0, a1 = vv(1333, 2)
    la, lb = hyp(LT(a0, N)), hyp(LT(a1, N))

    def constrain(y, ly, left0, right0):
        lo = left(smooth.one_l(i), left0)
        hi = D.from_succ(y, i, H(smooth.one_l(suc(i)), right0))
        return D.anti(hi, lo)

    def single(lx, ly, first, lx1, ly1, second):
        rel, lo, hi, out = split(first, 4)
        rel1, lo1, hi1, out1 = split(second, 4)
        idx = constrain(y, ly, lo, hi)
        idx1 = constrain(y1, ly1, lo1, hi1)
        raw = rw(idx, lambda j: R(x, j), rel)
        raw1 = rw(idx1, lambda j: R(x1, j), rel1)
        unique = use(hyp(singleton(b, i)), L(idx, ly))
        exp = apply(many(unique, (x, lx), (x1, lx1)), raw, raw1)
        return apply(many(hyp(respects(endpoint, b, N)), (x, lx), (a0, la), (a1, lb)), out, rw(flip(exp), lambda q: endpoint(q, a1), out1))
    first, second = hyp(event(O, i, a0)), hyp(event(O, i, a1))
    pr = wrap_ex(first, [x, y], lambda *ps: wrap_ex(second, [x1, y1], lambda *qs: single(*ps, *qs)))
    point = gen(i, intros([respects(endpoint, b, N), singleton(b, i)], intro_all([(a0, N), (a1, N)], intros([first.f, second.f], pr))))
    # Split into n consecutive children of width p.
    k, a = V(1311), V(1319)
    pos = hyp(LT(Z, p))

    def child(t):
        return event(p, add(mul(n, i), t), k)
    parent = event(mul(n, p), i, k)

    def from0(lx, ly, info):
        member, lo, hi, value = split(info, 4)

        def diff(gap, cert):
            def divided(lu, lr, quot):
                addr = add(mul(n, i), u)
                raw = balance(y, add(mul(p, addr), r), flip(cert), quot)
                less, great = D.under(p, y, pos, addr, r, lr, raw)
                bad = hyp(LE(n, u))
                err = lt_le(hi, derive(mul(mul(n, p), suc(i)), y, P.scale(p, bad), less))
                lu0 = prove_by_contra(bad.f, err, pa(15, y))
                hit = intro_exists(child(u), [(x, lx), (y, ly)], pack(member, less, great, value))
                return give(Bex(a, n, child(a)), u, lu0, hit)
            return wrap_ex(at(use(at(D.div, p), pos), gap), [u, r], divided)
        return smooth.gap_le(mul(mul(n, p), i), y, d, lo, diff)
    cov = wrap_ex(hyp(parent), [x, y], from0)
    split0 = gens([i, n, p], intro(pos.f, intro_all([(k, N)], intro(parent, cov))))
    # Reverse containment is also checked; all images use exactly the same endpoint graph.
    def back(lx, ly, info):
        member, lo, hi, value = split(info, 4)
        low = derive(mul(mul(n, p), i), y, lo, pa(5, mul(p, a)))
        high = lt_le(hi, derive(mul(p, suc(add(mul(n, i), a))), mul(mul(n, p), suc(i)), P.scale(p, D.discard(a, n, hyp(LT(a, n))))))
        return intro_exists(parent, [(x, lx), (y, ly)], pack(member, low, high, value))
    incl = gens([i, n, p], intro_all([(k, N), (a, n)], intro(child(a), wrap_ex(hyp(child(a)), [x, y], back))))
    identity, covered = map(hyp, top_tests(endpoint, b, p))
    lk = hyp(LT(k, twice(b)))

    def direct(ly, info):
        small, edge = split(info)
        l = left(flip(pa(9, p)), pa(5, y))
        r = H(eq(p, mul(p, suc(Z))), ly)
        return intro_exists(event(p, Z, k), [(k, lk), (y, small)], pack(edge, l, r, inst(identity, k, lk)))
    initial = gen(p, intros([identity.f, covered.f], intro_all([(k, twice(b))], get(inst(covered, k, lk), y, direct))))
    return gens([b, N], pack(point, split0, incl, initial))


if __name__ == '__main__':
    init_int(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
