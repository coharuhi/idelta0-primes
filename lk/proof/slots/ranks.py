"""Variable-radix addresses. No stored index word, no new LK rules."""
from common import *
import descend as Desc
import smooth as S


def init(path):
    global Z, O, h, B, U, m, large, powB, smaller, base, pm, pB, endpoint, more
    Desc.init(path)
    Z, O = W.Z, W.O
    h, B, U, m = map(V, range(4))
    smaller, base, powB, endpoint = map(hyp, conditions())
    pm = le_lt(pa(5, h), smaller)
    large = H(flip(base), L(S.zero_l(O), add_lt(pm, O)))
    pB = proj(powB, 0)
    more = Desc.descend(Desc.divide(S.dy_half()), Desc.divisor(), True)


def conditions():
    return [LT(h, m), EQ(B, suc(m)), S.dy(B), present(h, U)]


def tag(x, l):
    return EQ(add(x, l), add(O, mul(B, l)))


def marked(x):
    return sub(S.mark(x), S.q, B)


def rank(i, x):
    l, r = V(280), V(281)
    return AND(S.dy(x), Bex(l, suc(x), AND(tag(x, l), Bex(r, suc(x), EQ(l, add(mul(m, r), i))))))


def present(i, x):
    v = V(282)
    return Bex(v, suc(x), rank(i, v))


def address(i, x):
    v = V(283)
    return AND(rank(i, x), Ball(v, x, -rank(i, v)))


def ordinal(s, t):
    v = V(284)
    return Bex(v, suc(t), EQ(t, mul(s, mul(B, v))))


def forget(x, i, proof):
    dy, cert = split(proof)
    l = V(285)
    return pair(dy, get(cert, l, lambda bound, body: give(sub(S.witness(x), S.q, B), l, bound, proj(body, 0))))


def descend_one(x, mark, big, fn):
    dx, tags = split(mark)
    l = V(286)

    def got(_, val):
        small = apply(at(more, B, x, l), large, powB, dx, big, val)

        def step(lh, proof):
            eq, dy, t = split(proof, 3)
            z = V(288)
            value = pair(dy, get(t, z, lambda bound, info: give(sub(S.witness(V(287)), S.q, B), z, bound, proj(info, 0))))
            return fn(V(287), lh, eq, value)
        return get(small, V(287), step)
    return get(tags, l, got)


def spacing():
    # Simultaneous descent. For marked x<y, y=x*(B*w) for some w<=y.
    x, y, j, g, k, v = map(V, range(290, 296))

    def I(t):
        return Ball(y, t, Ball(x, y, chain(marked(x), marked(y), ordinal(x, y))))
    mx, my = hyp(marked(x)), hyp(marked(y))
    xy = hyp(LT(x, y))

    def close(t, proof):
        return intro_all([(y, t), (x, y)], intros([mx.f, my.f], proof))
    start = close(Z, absurd(hyp(LT(y, Z)), pa(5, y), ordinal(x, y)))
    ih = hyp(I(j))

    def handle(e):
        def at_y(bound, yprod, hy):
            def one(eq):
                val = combine(flip(yprod), flip(S.one_l(mul(B, g))), lift(eq, lambda a: mul(a, mul(B, g))))
                return give(ordinal(x, y), g, lt_trans(bound, at(D.gt, y)), val)

            def big(p):
                def at_x(_, xprod, hx):
                    # k<g by cancelling B.
                    comp = H(flip(yprod), L(flip(xprod), xy))
                    bad = hyp(LE(g, k))
                    kg = prove_by_contra(bad.f, comp, D.times_l(pB, bad))
                    prev = apply(inst(inst(ih, g, H(e, bound)), k, kg), hx, hy)

                    def lift_back(lv, eq):
                        final = combine(flip(yprod), lift(eq, lambda a: mul(B, a)), flip(pa(11, B, k, mul(B, v))),
                                      lift(xprod, lambda a: mul(a, mul(B, v))))
                        return give(ordinal(x, y), v, lt_trans(lv, add_lt(bound, O)), final)
                    return get(prev, v, lift_back)
                return descend_renamed(x, mx, p, k, at_x)
            return with_le(use(pa(7, x), proj(proj(mx, 0), 0)), big, one)
        big = le_lt(use(pa(7, x), proj(proj(mx, 0), 0)), xy)
        return descend_renamed(y, my, big, g, at_y)
    previous = apply(inst(inst(ih, y, hyp(LT(y, j))), x, xy), mx, my)
    result = cases(use(at(D.last, y, j), hyp(LT(y, suc(j)))), previous, handle(hyp(EQ(y, j))))
    all_ = induction(j, I(j), start, close(suc(j), result))
    a, b = V(296), V(297)
    return gen(b, inst(at(all_, suc(b)), b, at(D.gt, b)))


def descend_renamed(x, mark, big, v, fn):
    # Discharge all witnesses of the auxiliary tag before continuing.
    target = Bex(v, x, AND(EQ(mul(B, v), x), marked(v)))
    ans = descend_one(x, mark, big, lambda z, l, e, mk: give(target, z, l, pair(e, mk)))
    return get(ans, v, lambda lt, body: fn(lt, *split(body)))


def predecessor(keep_factor=False):
    # Before residue wrap, rank i+1 at x implies rank i at a smaller position.
    i, x, l, r, g, t, w = map(V, range(300, 307))
    size = hyp(LT(suc(i), m))
    premise = hyp(rank(suc(i), x))
    dx, cert = split(premise)
    goal = Bex(g, x, AND(EQ(mul(B, g), x), rank(i, g)) if keep_factor else rank(i, g))

    def wrap(_, info):
        eqn, res = split(info)

        def found(_, residue):
            # l=m*r+(i+1) is positive. 1 + l < 1 + B*l = x + l.
            lp = H(flip(residue), lt_le(at(D.zgt, i), right(pa(3, suc(i), mul(m, r)), D.in_sum(suc(i), mul(m, r)))))
            neq = H(flip(eqn), D.add_l(O, L(S.one_l(l), D.mul_lt(large, lp))))
            bad = hyp(LE(x, O))
            big = prove_by_contra(bad.f, neq, D.add_r(bad, l))
            div = apply(at(more, B, x, l), large, powB, dx, big, eqn)

            def child(lg, body):
                eq, dg, prev = split(body, 3)

                def got(lt, z):
                    tag0, add0 = split(z)
                    # l = 1+B*t = m*t+(t+1)
                    mt = mul(m, t)
                    expr = combine(flip(add0), tag0, pa(3, O, mul(B, t)),
                        lift(lift(base, lambda a: mul(a, t)), suc),
                        lift(distribute_right(m, O, t), suc),
                        lift(S.one_l(t), lambda a: suc(add(mt, a))), pa(2, mt, t, O))
                    bottom = right(flip(expr), D.in_sum(mt, suc(t)))
                    above = L(flip(residue), H(flip(D.succmul(m, r)), D.add_l(mul(m, r), size)))
                    bad = hyp(LT(r, t))
                    into = D.times_l(pm, D.discard(r, t, bad))
                    lower = prove_by_contra(bad.f, above, le_le(into, bottom))

                    def diff(d, relation):
                        md = mul(m, d)
                        same = combine(flip(pa(2, mt, md, suc(i))),
                            lift(flip(pa(14, m, t, d)), lambda a: add(a, suc(i))),
                            lift(relation, lambda a: add(mul(m, a), suc(i))), flip(residue), expr)
                        e = cancel_left(same, add(md, suc(i)), suc(t))
                        val = combine(pa(3, O, t), flip(e), flip(pa(2, md, i, O)), pa(3, add(md, i), O))
                        residue_child = cancel_left(val, t, add(md, i))
                        small = le_lt(le_le(D.factor(pm, d), right(flip(residue_child), D.in_sum(md, i))), lt)
                        proof = intro_exists(-W.expr[-rank(i, g)][2], [(t, lt)], pair(tag0,
                             give(Bex(V(281), suc(g), EQ(t, add(mul(m, V(281)), i))), d, small, residue_child)))
                        return give(goal, g, lg, pack(eq, dg, proof) if keep_factor else pair(dg, proof))
                    return S.gap_le(t, r, w, lower, diff)
                return get(prev, t, got)
            return get(div, g, child)
        return get(res, r, found)
    return gens([i, x], intros([size.f, premise.f], get(cert, l, wrap)))


def prefix(prev):
    # At any position of rank i<m, each rank j<=i occurs no later.
    i, x, j, g, r = map(V, range(310, 315))

    def claim(k):
        return IF(LT(k, m), Ball(x, suc(U), IF(rank(k, x), Ball(j, suc(k), present(j, x)))))
    lx = hyp(LT(x, suc(U)))

    def wrap(k, res):
        return intro(LT(k, m), gen(x, intros([lx.f, rank(k, x)], gen(j, intro(LT(j, suc(k)), res)))))

    def same(k, e):
        return give(present(j, x), x, at(D.gt, x), rw(flip(e), lambda y: rank(y, x), hyp(rank(k, x))))
    eq0 = D.anti(D.from_succ(j, Z, hyp(LT(j, suc(Z)))), pa(5, j))
    start = wrap(Z, same(Z, eq0))
    size = hyp(LT(suc(i), m))
    ih = use(hyp(claim(i)), lt_trans(at(D.gt, i), size))
    pred = apply(at(prev, i, x), size, hyp(rank(suc(i), x)))

    def child(lg, prior):
        exists = inst(use(inst(ih, g, lt_trans(lg, lx)), prior), j, hyp(LT(j, suc(i))))
        return get(exists, r, lambda lr, proof: give(present(j, x), r, lt_trans(lr, add_lt(lg, O)), proof))
    ans = cases(use(at(D.last, j, suc(i)), hyp(LT(j, suc(suc(i))))), get(pred, g, child),
              same(suc(i), hyp(EQ(j, suc(i)))))
    return induction(i, claim(i), start, wrap(suc(i), ans))


def least():
    # If there were no first occurrence at or below U there could be no occurrence.
    i, k, x, y = map(V, [315, 316, 53, 283])
    target = Bex(x, suc(U), address(i, x))

    def C(y):
        return Ball(x, y, IF(LT(x, suc(U)), -rank(i, x)))

    def close(end, pr):
        return gen(x, intros([LT(x, end), LT(x, suc(U))], pr))
    start = close(Z, absurd(hyp(LT(x, Z)), pa(5, x), -rank(i, x)))
    ih = hyp(C(k))
    lx = hyp(LT(x, suc(U)))

    def at_end(eq):
        small = hyp(LT(y, x))
        out = inst(ih, y, H(eq, small))
        minimal = gen(y, intro(small.f, use(out, lt_trans(small, lx))))
        # Make the binder match address's binder by reusing its variable.
        formed = give(target, x, lx, pair(hyp(rank(i, x)), minimal))
        return prove_by_contra(rank(i, x), formed, hyp(-target))
    last = cases(use(at(D.last, x, k), hyp(LT(x, suc(k)))), use(inst(ih, x, hyp(LT(x, k))), lx),
               at_end(hyp(EQ(x, k))))
    full = at(induction(k, C(k), start, close(suc(k), last)), suc(U))

    def excludes(lr, pr):
        no = use(inst(full, y, lr), lr)
        return prove_by_contra(-target, pr, no)
    return gen(i, intro(present(i, U), get(hyp(present(i, U)), y, excludes)))


def frame():
    i, j, u, v, w = map(V, range(51, 56))
    prev = predecessor()
    all_ = prefix(prev)
    minimum = least()

    def exists(lx, body):
        claim = use(inst(use(at(all_, h), smaller), u, lx), body)
        raw = inst(claim, i, hyp(LT(i, suc(h))))
        return use(at(minimum, i), get(raw, v, lambda lv, rv:
            give(present(i, U), v, lt_le(lv, D.add_r(D.from_succ(u, U, lx), O)), rv)))
    existence = intro_all([(i, suc(h))], get(endpoint, u, exists))

    def minimality(a, b, au, av, lt):
        return absurd(inst(proj(av, 1), a, lt), proj(au, 0), EQ(u, v))
    au, av = map(hyp, [address(i, u), address(i, v)])
    eq = tri(u, v, lambda lt: minimality(u, v, au, av, lt), lambda e: e, lambda lt: minimality(v, u, av, au, lt))
    unique = intro_all([(i, suc(h)), (u, suc(U)), (v, suc(U))], intros([au.f, av.f], eq))
    # Every rank j<=i occurs below the first rank i+1, so that its own
    # least occurrence is even earlier. Spacing then follows by descent.
    au, av = map(hyp, [address(j, u), address(suc(i), v)])
    li, lj, lv = map(hyp, [LT(i, h), LT(j, suc(i)), LT(v, suc(U))])
    short = le_lt(D.discard(i, h, li), smaller)
    z, g = V(320), V(321)

    def prior(lg, rg):
        cover = use(inst(use(at(all_, i), lt_trans(at(D.gt, i), short)), g, lt_trans(lg, lv)), rg)

        def earlier(lz, rz):
            bad = hyp(LT(z, u))
            le = prove_by_contra(bad.f, rz, inst(proj(au, 1), z, bad))
            return le_lt(le, le_lt(D.from_succ(z, g, lz), lg))
        return get(inst(cover, j, lj), z, earlier)
    uv = get(apply(at(prev, i, v), short, proj(av, 0)), g, prior)
    sep = apply(inst(at(spacing(), v), u, uv), forget(u, j, proj(au, 0)), forget(v, suc(i), proj(av, 0)))
    goal = E(w, EQ(v, mul(u, mul(B, w))))
    witness = get(sep, z, lambda _, f: choose(goal, z, f))
    separation = intro_all([(i, h), (j, suc(i)), (u, suc(U)), (v, suc(U))], intros([au.f, av.f], witness))
    return pB, existence, unique, separation


def theorem():
    return gens([h, B, U, m], intros(conditions(), pack(*frame())))


if __name__ == "__main__":
    import sys
    init(sys.argv[1])
    W.finish(theorem())
