"""Derive the two column moments by double counting an orthogonal array."""
from anchor import value
from actual import *
import sums as S


def point_mass(axes, scan, pred, one, none):
    # The prefix is 1 iff the unique point has appeared.
    i = scan.i
    n = S.limits[i]
    p, q = vs(630, 2)

    def hit(t):
        return Bex(p, t, pred(p))

    def mark(t):
        return both(implies(hit(t), eq(scan(t), W.O)), implies(-hit(t), eq(scan(t), W.Z)))
    exists = assume('has a point', bounded_all(guards(axes), hit(n)))
    uniq = assume('point unique', bounded_all(guards(axes), Ball(q, n, Ball(i, n,
                chain(pred(q), pred(i), EQ(q, i))))))

    def local(e, rule):
        return many(rule, *[(a, e.bound(a, S.limits[a])) for a in axes])

    def start(e):
        zero = scan.zero.use(e)
        absurd0 = get(hyp(hit(W.Z)), q, lambda l, _: absurd(l, pa(5, q), EQ(e(scan(W.Z)), W.O)))
        return pair(intro(hit(W.Z), absurd0), intro(-hit(W.Z), zero))

    def step(e, old):
        h = e.bound(i, n)
        inc = scan.step.use(e)
        high, low = split(old)

        def new(event):
            def coincides(l, p0):
                same = apply(many(local(e, uniq), (q, lt_trans(l, h)), (i, h)), p0, event)
                return L(same, l)
            earlier = prove_by_contra(hit(i), get(hyp(hit(i)), q, coincides), pa(15, i))
            cur = give(hit(suc(i)), i, at(D.gt, i), event)
            post = combine(inc, eqop(use(low, earlier), one(e, event), add), smooth.zero_l(W.O))
            failure = absurd(cur, hyp(-hit(suc(i))), EQ(e(scan(suc(i))), W.Z))
            return pair(intro(cur.f, post), intro(-cur.f, failure))

        def same(miss):
            eqn = combine(inc, lift(none(e, miss), lambda w: add(e(scan(i)), w)), pa(1, e(scan(i))))

            def earlier(l, pr):
                a = give(hit(i), q, hyp(LT(q, i)), pr)
                b = rw(hyp(EQ(q, i)), pred, pr)
                return cases(use(at(D.last, q, i), l), a, absurd(b, miss, hit(i)))
            lifted = get(hyp(hit(i)), q, lambda l, p0: give(hit(suc(i)), q, lt_trans(l, at(D.gt, i)), p0))
            back = get(hyp(hit(suc(i))), q, earlier)
            absent = prove_by_contra(hit(i), lifted, hyp(-hit(suc(i))))
            return pair(intro(hit(suc(i)), trans(eqn, use(high, back))),
                        intro(-hit(suc(i)), trans(eqn, use(low, absent))))
        return by_cases(pred(i), new, same)
    r = at_end(rolling(axes, i, n, mark(i), start, step), i, n)
    return prove(axes, eq(scan(), W.O), lambda e: use(proj(r.use(e), 0), local(e, exists)))


def unit(axes, scan, pred):
    return point_mass(axes, scan, pred, lambda e, p: value(e, scan.weight, p), lambda e, p: value(e, scan.weight, p))


def joint_unit(axes, scan, f, g):
    a, b = scan.weight.parts
    i = scan.i

    def pos(e, p):
        left, right = split(p)
        return as_eq(eqop(value(e, a, left), value(e, b, right), mul), e(scan.weight), W.O)

    def neg(e, p):
        ha, hb = f(i), g(i)

        def zero1(no):
            return as_eq(eqop(value(e, a, no), refl(e(b)), mul), e(scan.weight), W.Z)

        def zero2(yes):
            no = prove_by_contra(hb, pair(yes, hyp(hb)), p)
            return as_eq(eqop(refl(e(a)), value(e, b, no), mul), e(scan.weight), W.Z)
        return by_cases(ha, zero2, zero1)
    return point_mass(axes, scan, lambda i: AND(f(i), g(i)), pos, neg)


def detail(a, b, e, proof):
    return as_eq(proof, e(a), e(b))


def build():
    m, R0, G, i, x, z, l = vs(600, 7)
    Z, O = W.Z, W.O
    S.limits.update({i: m, x: R0, z: R0, l: suc(R0)})
    rr = num(R0)
    # Index i describes a curve. Its two points are the graphs X and Z.
    a = atom('left', 1)
    b = atom('right', 1)
    w = atom('weight', 1)
    f = atom('x', 2)
    g = atom('z', 2)
    fx = lambda i, x: R(address(f.tag, [i, x]), Z)
    gz = lambda i, z: R(address(g.tag, [i, z]), Z)
    ha, hb = f(i, x), g(i, z)
    va, vb = a(i), b(i)
    aa = Scan('first', i, [], va)
    ab = Scan('second', i, [], vb * va)
    wx = Scan('weights', x, [], w(x))
    wz = Scan('weights z', z, [], w(z))
    ix = Scan('x row', x, [i], ha)
    iz = Scan('z row', z, [i], hb)
    joint = Scan('unique row', i, [x, z], ha * hb)
    xmass = Scan('x fibers', i, [x], ha)
    xscore = Scan('score fibers', i, [x], ha * vb)
    read_a = given('left transport', [i, x], implies(fx(i, x), eq(va, rr * w(x))))
    read_b = given('right transport', [i, z], implies(gz(i, z), eq(vb, rr * w(z))))
    has_x = unit([i], ix, lambda x: fx(i, x))
    has_z = unit([i], iz, lambda z: gz(i, z))
    easy = joint_unit([x, z], joint, lambda i: fx(i, x), lambda i: gz(i, z))
    # For each of four matrices sum over i and then j, and in the opposite order.
    def count_fiber():
        # Sum the joint indicator first over rows, then over z and vice versa.
        order1 = Scan('by z', z, [x], joint())
        inner = Scan('z across', z, [x, i], ha * hb)
        order2 = Scan('by i', i, [x], inner())
        partial = Scan('partial', i, [x, l], inner(l))
        swap = switch([x], i, z, joint, order1, inner, order2, partial, l)
        opposite = prove([x, i, z], eq(ha * hb, hb * ha), lambda e: pa(12, e(ha), e(hb)))
        summed = integrate(opposite, z, [inner, iz])

        def resolve(e):
            sub = lift(has_z.use(e), lambda y: mul(e(ha), y))
            return detail(inner(), ha, e, trans(summed.use(e), sub))
        full = integrate(prove([x, i], eq(inner(), ha), resolve), i, [order2, xmass])
        alt = integrate(easy, z, [order1])

        def finish(e):
            return detail(xmass(), rr, e, combine(flip(full.use(e)), swap.use(e), alt.use(e)))
        return prove([x], eq(xmass(), rr), finish)
    mass = count_fiber()
    # To integrate the weighted identity in both directions use the actual
    # row weight on the left and the transported weight on the right.
    def weighted(label, axes, j, hit, raw, other, transport, unit0, pre, summed, wx0, outer, ans):
        atom = hit.parts[0]
        test = R(address(atom.tag, hit.parts[1]), Z)
        lhs = (hit * other) * raw
        rhs = (other * hit if j == z else hit if not axes and other == num(O) else hit * other) * (rr * w(j))

        def pointwise(e):
            def yes(hit0):
                pr = use(transport.use(e), hit0)
                return detail(lhs, rhs, e, lift(pr, lambda y: mul(e(hit * other), y)))

            def no(miss):
                vanish = value(e, hit, miss)

                def nil(term):
                    return as_eq(lift(vanish, lambda y: mul(mul(y, e(other)), e(term))), e((hit * other) * term), Z)
                return detail(lhs, rhs, e, trans(nil(raw), flip(nil(rr * w(j)))))
            return by_cases(test, yes, no)
        mj = Scan(label + 'i', i, axes + [j], lhs)
        mji = Scan(label + 'ji', j, axes, mj())
        mi = Scan(label + 'j', j, axes + [i], lhs)
        mij = Scan(label + 'ij', i, axes, mi())
        cut0 = Scan(label + 'rect', i, axes + [l], mi(l))
        swap = switch(axes, i, j, mj, mji, mi, mij, cut0, l)
        # Instead integrate a syntactically distributed copy so that the
        # row calculation uses the singleton scan.
        row = integrate(prove(axes + [i, j], eq(lhs, other * raw * hit), lambda e: P.identity_eq(e(lhs), e(other * raw * hit))),
                      j, [mi, unit0[0]])
        col = integrate(prove(axes + [i, j], eq(lhs, rhs), pointwise), i, [mj, pre])

        def make_row(e):
            q = lift(unit0[1].use(e), lambda y: mul(e(other * raw), y))
            return detail(mi(), outer.weight, e, trans(row.use(e), q))

        def make_col(e):
            q = lift(summed.use(e), lambda y: mul(e(rr * w(j)), y))
            return detail(mj(), ans[0], e, trans(col.use(e), q))
        sl = integrate(prove(axes + [i], eq(mi(), outer.weight), make_row), i, [mij, outer])
        sr = integrate(prove(axes + [j], eq(mj(), ans[0]), make_col), j, [mji, wx0])

        def finish(e):
            return detail(outer(), ans[1], e, combine(flip(sl.use(e)), swap.use(e), sr.use(e)))
        return prove(axes, eq(outer(), ans[1]), finish)
    mw = rr * w(z)
    score = weighted('score', [x], z, hb, vb, ha, read_b, (iz, has_z), joint, easy, wz, xscore, (mw, rr * wz()))
    scale = rr.sq()
    column = weighted('column', [], x, ha, va, num(O), read_a, (ix, has_x), xmass, mass, wx, aa,
                    (scale * w(x), scale * wx()))
    prod = weighted('product', [], x, ha, va, vb, read_a, (ix, has_x), xscore, score, wx, ab,
                    (scale * wz() * w(x), scale * wz() * wx()))
    return close([m, R0, G], pair(column.pr, prod.pr))


if __name__ == '__main__':
    init(sys.argv[1])
    G = V(602)
    home = Actual(['x', 'z'], {'left': twice(mul(V(601), G)), 'right': twice(mul(V(601), G)), 'weight': twice(G)})
    home.binder = lambda t: {'first': 3, 'second': 4, 'weights z': 7}.get(t.name, t.tag)
    W.finish(build())
