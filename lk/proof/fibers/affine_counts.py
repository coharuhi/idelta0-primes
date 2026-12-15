"""Average over a single affine label. A pair of predicates costs at most q times the product count."""
from fibers import *
import affine as AF, fibers as FB
from blocks import intro_exists


def setup_state(path):
    boot(path)
    global Z, O, frm, high, guards, derive, N, q, c, d, P0, x, y, z, j, k, r, a, b, u, v, t0, t1, t2, x1, x2
    Z, O, frm, high, guards, derive = C.Z, C.O, C.frm, C.high, C.guards, C.derive
    N, q, c, d = vv(200, 4)
    AF.N, AF.Z, AF.O = N, Z, O
    P0 = mul(N, N)
    x, y, z, j, k, r, a, b, u, v, t0, t1, t2, x1, x2 = vv(550, 15)


def yes(i):
    return R(sums.address(146, [i]), Z)


def other(i):
    return R(sums.address(147, [i]), Z)


def full(i):
    return EQ(i, i)


def address(a, b):
    return add(mul(N, b), a)


def packet(x, u, v, j=None):
    a, b = vv(565, 2)
    clause = AF.value(d, a, b, v) if j == None else AF.code(c, d, b, u, v, j)
    return Bex(a, N, Bex(b, N, conj(EQ(x, address(a, b)), AF.value(c, a, b, u), clause)))


def on_second(x, u):
    v = V(567)
    return Bex(v, N, AND(other(v), packet(x, u, v)))


def both0(x):
    u = V(568)
    return Bex(u, N, AND(yes(u), on_second(x, u)))


def frame0(ns):
    return [*guards, *[LE(n, high) for n in ns]]


def apply_bound(n, m, B, dom0, ran0, fiber0):
    def edit(t, v):
        tag, args = PN.locate(t)
        if v == Z:
            if tag == 143 and len(args) == 1:
                return dom0(*args)
            if tag == 144 and len(args) == 1:
                return ran0(*args)
            if tag == 145 and len(args) == 2:
                return fiber0(*args)
        return R(t, v)
    return apply(at(expand.copy('fibers', edit), *frm, n, m, B), *map(hyp, frame0([n, m])))


def cast(q, lt):
    return right(pa(10, q), D.from_succ(D.data(lt)[0], mul(q, O), lt))


def reindex(pr, n):
    i = V(503)
    return intro_all([(i, n)], inst(pr, i, hyp(LT(i, n))))


def prove():
    pos, less, upper = map(hyp, [LT(Z, N), LT(c, d), LT(d, q)])
    source = use(at(reuse.copy('affine'), N, q), pos)
    codes, inject = split(apply(at(proj(source, 1), c, d), less, upper))
    lu, lv, lj = hyp(LT(u, N)), hyp(LT(v, N)), hyp(LT(j, q))
    sub = facts(P0, lambda x: packet(x, u, v, j))
    i0, i1 = vv(471, 2)
    a0, b0 = vv(570, 2)
    left0, right0 = map(hyp, [packet(i0, u, v, j), packet(i1, u, v, j)])

    def unique(la, lb, m, la0, lb0, g):
        t, h, z = split(m, 3)
        w, h0, z0 = split(g, 3)
        ins = many(inject, (a, la), (b, lb), (a0, la0), (b0, lb0), (u, lu), (v, lv), (j, lj))
        eq1, eq2 = split(apply(ins, h, h0, z, z0))
        eq = P.both(lift(eq2, lambda t: mul(N, t)), eq1, add)
        return combine(t, eq, flip(w))
    uniq = wrap_ex(left0, [a, b], lambda *ps: wrap_ex(right0, [a0, b0], lambda *qs: unique(*ps, *qs)))
    uniq = intro_all([(i0, P0), (i1, P0)], intros([left0.f, right0.f], uniq))
    single = use(sub[3], uniq)
    # First cover all labels with fixed outputs u,v by the q possible wrap counts.
    w = V(504)
    lw = hyp(LT(w, bound(P0)))

    def single_bound():
        small = use(inst(single, w, lw), hyp(count(P0, lambda x: packet(x, u, v, j), w)))
        return intro_all([(j, q)], intro(full(j), intro_all([(w, bound(P0))], intro(count(P0, lambda x: packet(x, u, v, j), w), small))))
    single0 = reindex(single_bound(), q)
    sx, k = V(505), V(514)

    def cover_trip(la, lb, info):
        ix, s0, s1 = split(info, 3)
        hits = apply(many(codes, (a, la), (b, lb), (u, lu), (v, lv)), s0, s1)

        def choose(lj, rel):
            packet0 = intro_exists(packet(sx, u, v, j), [(a, la), (b, lb)], pack(ix, s0, rel))
            return give(Bex(k, q, AND(full(k), packet(sx, u, v, k))), j, lj, pair(refl(j), packet0))
        return get(hits, j, choose)
    ev = hyp(packet(sx, u, v))
    cov = intro_all([(sx, P0)], intro(ev.f, wrap_ex(ev, [a, b], cover_trip)))
    p0 = apply_bound(P0, q, O, lambda x: packet(x, u, v), full, lambda j, x: packet(x, u, v, j))
    allpair, allq, low = split(apply(p0, single0, cov), 3)
    print("first cover", W.proofs, flush=True)

    def cap_of_q(lt, hit):
        g = hyp(count(P0, lambda x: packet(x, u, v), w))
        rule = apply(many(low, (w, lw), (z, lt)), g, hit)
        return le_le(rule, derive(mul(O, z), q, cast(q, lt)))
    bound0 = get(allq, z, cap_of_q)

    def fiber_cut(var, pred, proof, fn):
        value = intro_all([(var, N)], intro(pred(var), intro_all([(w, bound(P0))], intro(count(P0, fn, w), proof))))
        return reindex(value, N)
    bounds = fiber_cut(v, other, bound0, lambda x: packet(x, u, v))

    def existing(ev, ran, fn):
        claim = hyp(ev(sx))

        def unwrap(lb, hit):
            return give(Bex(k, N, AND(ran(k), fn(k, sx))), r, lb, hit)
        return intro_all([(sx, P0)], intro(claim.f, get(claim, r, unwrap)))
    mid = lambda t: on_second(t, u)
    cells = lambda vv, xx: packet(xx, u, vv)
    p1 = apply_bound(P0, N, q, mid, other, cells)
    allmid, allv, middle = split(apply(p1, bounds, existing(mid, other, cells)), 3)
    print("second cover", W.proofs, flush=True)
    lv0 = hyp(LT(t2, bound(N)))
    countv = hyp(count(N, other, t2))
    part = apply(many(middle, (w, lw), (t2, lv0)), hyp(count(P0, mid, w)), countv)
    top = fiber_cut(u, yes, part, mid)
    p2 = apply_bound(P0, N, mul(q, t2), both0, yes, lambda t, s: on_second(s, t))
    allhits, allu, final = split(apply(p2, top, existing(both0, yes, lambda t, s: on_second(s, t))), 3)
    lt0, lt1 = hyp(LT(t0, bound(P0))), hyp(LT(t1, bound(N)))
    tests = list(map(hyp, [count(P0, both0, t0), count(N, yes, t1), countv.f]))
    eq = apply(many(final, (t0, lt0), (t1, lt1)), *tests[:2])
    eq = derive(t0, mul(q, mul(t1, t2)), eq)
    ans = intro_all([(t0, bound(P0)), (t1, bound(N)), (t2, bound(N))], intros([p.f for p in tests], eq))
    # Supply all three counts independently, including when a target predicate is empty.
    avail0 = facts(P0, both0)[0]
    avail1 = facts(N, yes)[0]
    avail2 = facts(N, other)[0]
    return gens([*frm, N, q, c, d], intros([*frame0([P0, N, q]), pos.f, less.f, upper.f], pack(avail0, avail1, avail2, ans)))


if __name__ == '__main__':
    setup_state(sys.argv[1])
    emit_lk.finish(sys.argv[1], prove())
