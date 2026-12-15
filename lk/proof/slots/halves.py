"""Flipping the bit d switches the two length-d children of one aligned interval."""
from xormask import *
from fourguesses import truthproof


def change(n, d, x, y):
    return graph(n, lambda k: EQ(k, d), x, y)


def item(n, d, x, l):
    v = V(2356)
    return Bex(v, suc(x), conj(EQ(l, mul(d, v)), LE(l, x), LT(x, add(l, d))))


def location(n, d, x, l):
    return AND(LE(add(l, d), n), item(n, d, x, l))


def match(n, d, x, y):
    l = V(2357)

    def before(x, y):
        return AND(item(n, d, x, l), item(n, d, y, add(l, d)))
    return Bex(l, n, AND(location(n, twice(d), x, l), OR(before(x, y), before(y, x))))


def either(p, f, rev):
    return intro(-f, p) if rev else prove_by_contra(-OR(p.f, f), p, proj(hyp(-OR(p.f, f)), 0))


def boole(goal, atoms, *proofs):
    def more(q):
        if len(q) < len(atoms):
            def step(h):
                return more([*q, h])
            return by_cases(atoms[len(q)], step, step)
        truth = {r.f: r for r in q}
        for p in proofs:
            ok, v = truthproof(p.f, truth)
            if not ok:
                return absurd(p, v, goal)
        ok, v = truthproof(goal, truth)
        assert ok
        return v
    return more([])


def neq(lt):
    a, b = D.data(lt)
    return prove_by_contra(EQ(a, b), L(hyp(EQ(a, b)), lt), pa(15, b))


def point(n, d, q, x, l, px, lo, hi, eq):
    low = le_le(D.factor(px, q), left(eq, lo))
    return give(item(n, d, x, l), q, D.bounded_succ(low), pack(eq, lo, hi))


def proof():
    n, d, x, y, p, r, c, t = vv(2348, 8)
    j = V(2450)
    z = W.Z

    def changebit(a, b):
        return EQ(a, d) if b == z else R(a, b)
    flat = expand.copy('flatbits', changebit)
    perm = expand.copy('xormask', changebit)
    extend = reuse.copy('bitappend')
    dn, dd = hyp(Y.dy(n)), hyp(Y.dy(d))
    pd = proj(dd, 0)
    small = hyp(LT(d, n))
    lx, ly = hyp(LT(x, n)), hyp(LT(y, n))
    given = hyp(change(n, d, x, y))
    unique = proj(proj(use(at(perm, n), dn), 0), 1)
    b = twice(d)
    db = use(at(A.dbl, d), dd)
    pb = proj(db, 0)
    mid = add_pos_left(d, pd)
    divides = apply(at(E0.divide(row.half), b, n), apply(at(A.spacing, d, n), dd, dn, small), db, dn)
    l = mul(b, p)

    def size(lr, law):
        hr = trans(pa(12, r, b), law)

        def quotient(lp, lc, eq):
            lo, hi = D.under(b, x, pb, p, c, lc, eq)
            pr = prove_by_contra(LE(r, p), lx,
                     le_le(left(law, D.times_l(pb, hyp(LE(r, p)))), lo))
            fits = right(law, left(D.succmul(b, p), D.times_l(pb, D.discard(p, r, pr))))
            small_l = le_lt(lo, lx)
            top = pair(fits, point(n, b, p, x, l, pb, lo, H(D.succmul(b, p), hi), refl(l)))
            dj = hyp(Y.dy(j))
            bigger = lt_le(mid, D.factor(proj(dj, 0), b))
            bigger = H(pa(12, j, b), bigger)
            ident = iff(bit(j, p), xor(bit(j, p), EQ(mul(b, j), d)))
            high = intro_all([(j, r)], intro(dj.f, boole(ident, [bit(j, p), EQ(mul(b, j), d)], neflip(neq(bigger)))))

            def adjacent(a, la, same, rev):
                h = add(a, d)
                w = add(l, a)
                v = add(l, h)
                blank, full, lh, rest = split(apply(at(extend, d, a), dd, la), 4)

                def toggle(first, last):
                    target = iff(bit(j, last), xor(bit(j, first), EQ(j, d)))

                    def prior(lt):
                        f = use(inst(rest, j, lt), dj)
                        return boole(target, [bit(j, h), bit(j, a), EQ(j, d)], f, neq(lt))

                    def exact(e):
                        return boole(target, [bit(j, h), bit(j, a), EQ(j, d)], rw(flip(e), lambda k: -bit(k, a), blank), rw(flip(e), lambda k: bit(k, h), full), e)

                    def after(lt):
                        return absurd(hyp(LT(j, b)), apply(at(A.spacing, d, j), dd, dj, lt), target)
                    return intro_all([(j, b)], intro(dj.f, tri(j, d, prior, exact, after)))
                first, last, lf, ll = (h, a, lh, lt_trans(la, mid)) if rev else (a, h, lt_trans(la, mid), lh)
                other = w if rev else v
                lot = lt_le(D.add_l(l, ll), fits)
                switched = apply(at(flat, b, r, p, first, p, last), db, lf, ll, high, toggle(first, last))
                switched = intro_all([(j, mul(r, b))], inst(switched, j, hyp(LT(j, mul(r, b)))))
                switched = rw(hr, lambda u: change(u, d, add(l, first), other), switched)
                switched = rw(flip(same), lambda u: change(n, d, u, other), switched)
                right_y = apply(many(unique, (x, lx), (y, ly), (other, lot)), given, switched)
                leftbit = point(n, d, twice(p), w, l, pd, D.in_sum(l, a), D.add_l(l, la), P.identity_eq(l, mul(d, twice(p))))
                bound = P.adjust(D.in_sum(add(l, d), a), add(l, d), v)
                end = H(P.identity_eq(add(l, b), add(add(l, d), d)), D.add_l(l, lh))
                rightbit = point(n, d, suc(twice(p)), v, add(l, d), pd, bound, end, P.identity_eq(add(l, d), mul(d, suc(twice(p)))))
                F = lambda x, y: AND(item(n, d, x, l), item(n, d, y, add(l, d)))
                both = pair(leftbit, rightbit)
                if rev:
                    at0 = rw(flip(same), lambda u: F(w, u), both)
                    at1 = rw(flip(right_y), lambda u: F(u, x), at0)
                    together = either(at1, F(x, y), True)
                else:
                    at0 = rw(flip(same), lambda u: F(u, v), both)
                    at1 = rw(flip(right_y), lambda u: F(x, u), at0)
                    together = either(at1, F(y, x), False)
                return give(match(n, d, x, y), l, small_l, pair(top, together))

            def second(ge):
                def diff(a, e):
                    le = prove_by_contra(LE(d, a), L(flip(e), lc), D.plus_l(d, hyp(LE(d, a))))
                    same = trans(eq, lift(trans(flip(e), pa(3, d, a)), lambda u: add(l, u)))
                    return adjacent(a, le, same, True)
                return Y.gap_le(d, c, t, ge, diff)
            return by_cases(LT(c, d), lambda lt: adjacent(c, lt, eq, False), second)
        return wrap_ex(at(use(at(D.div, b), pb), x), [p, c], quotient)
    result = get(divides, r, size)
    return gens([n, d, x, y], intros([dn.f, dd.f, small.f, lx.f, ly.f, given.f], result))


if __name__ == '__main__':
    A.init0(sys.argv[1])
    W.finish(proof())
