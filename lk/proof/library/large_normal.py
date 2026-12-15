"""Small coefficient arithmetic in the untrusted writer. Every equation is expanded using ordinary LK."""
from common import *
import polynomial as P
from functools import cache


def setup_normal(atoms=()):
    # A polynomial is a tuple of (coefficient-free monomial, positive multiplicity).
    # All memoized data is local to this proof stream.
    Z, O = W.Z, W.O
    atoms = frozenset(atoms)
    numerals = [Z, O]

    def number(n):
        while len(numerals) <= n:
            numerals.append(suc(numerals[-1]))
        return numerals[n]

    @cache
    def amount(f):
        k, v = f
        return k if v == 1 else mul(number(v), k)

    @cache
    def form(p):
        if not p:
            return Z
        if len(p) == 1:
            return amount(p[0])
        return add(amount(p[0]), form(p[1:]))

    @cache
    def numeric(n, m, op):
        a, b = number(n), number(m)
        if op == add:
            if not m:
                return pa(1, a)
            if not n:
                return trans(pa(3, Z, b), pa(1, b))
            if m == 1:
                return refl(suc(a))
            if m > n:
                return trans(pa(3, a, b), numeric(m, n, add))
            return trans(flip(pa(2, a, number(m - 1), O)), P.wrap(numeric(n, m - 1, add), suc))
        if not m:
            return pa(9, a)
        if m == 1:
            return pa(10, a)
        if m > n:
            return trans(pa(12, a, b), numeric(m, n, mul))
        return P.link(pa(14, a, number(m - 1), O), P.both(numeric(n, m - 1, mul), pa(10, a), add), numeric(n * (m - 1), n, add))

    def package(k, n):
        return trans(pa(12, O, k), pa(10, k)) if n == 1 else refl(mul(number(n), k))

    @cache
    def merge_equal(k, n, m):
        return P.link(P.both(flip(package(k, n)), flip(package(k, m)), add),
                  flip(distribute_right(number(n), number(m), k)),
                  lift(numeric(n, m, add), lambda t: mul(t, k)))

    def four0(a, b, c, d, op, assoc, comm):
        return combine(pa(assoc, a, b, op(c, d)), lift(flip(pa(assoc, b, c, d)), lambda t: op(a, t)),
                  lift(pa(comm, b, c), lambda t: op(a, op(t, d))),
                  lift(pa(assoc, c, b, d), lambda t: op(a, t)), flip(pa(assoc, a, c, op(b, d))))

    @cache
    def merge(p, q):
        a, b = form(p), form(q)
        if not q:
            return p, pa(1, a)
        if not p or p[0][0] > q[0][0]:
            r, eq = merge(q, p)
            return r, trans(pa(3, a, b), eq)
        x, m = p[0]
        y, n = q[0]
        if x < y:
            if len(p) == 1:
                return p + q, refl(add(a, b))
            r, eq = merge(p[1:], q)
            return (p[0],) + r, P.link(pa(2, amount(p[0]), form(p[1:]), b), P.wrap(eq, lambda t: add(amount(p[0]), t)))
        merged = merge_equal(x, m, n)
        term = ((x, m + n),)
        if len(p) == len(q) == 1:
            return term, merged
        if len(q) == 1:
            r, eq = merge(q, p)
            return r, trans(pa(3, a, b), eq)
        if len(p) == 1:
            return term + q[1:], P.link(flip(pa(2, a, amount(q[0]), form(q[1:]))), lift(merged, lambda t: add(t, form(q[1:]))))
        h = four0(amount(p[0]), form(p[1:]), amount(q[0]), form(q[1:]), add, 2, 3)
        r, eq = merge(p[1:], q[1:])
        return term + r, P.link(h, P.both(merged, eq, add))

    @cache
    def product(p, q):
        a, b = form(p), form(q)
        if not q:
            return (), pa(9, a)
        if not p or len(p) > 1 and len(q) == 1:
            r, eq = product(q, p)
            return r, trans(pa(12, a, b), eq)
        if len(q) > 1:
            x, e0 = product(p, q[:1])
            y, e1 = product(p, q[1:])
            r, eq = merge(x, y)
            return r, P.link(pa(14, a, amount(q[0]), form(q[1:])), P.both(e0, e1, add), eq)
        x, m = p[0]
        y, n = q[0]
        swap = four0(number(m), x, number(n), y, mul, 11, 12)
        if y == O:
            plain = pa(10, x)
        elif x == O:
            plain = trans(pa(12, O, y), pa(10, y))
        elif x in atoms or y in atoms:
            plain = refl(mul(x, y)) if x <= y else pa(12, x, y)
        else:
            plain = P.merge('*', x, y)
        k = D.data(plain)[1]
        r = ((k, m * n),)
        return r, P.link(P.both(flip(package(x, m)), flip(package(y, n)), mul), swap,
                    P.both(numeric(m, n, mul), plain, mul), package(k, m * n))

    @cache
    def norm(t):
        tag, *args = W.expr[t]
        if tag not in ('+', '*') or t in atoms:
            return (() if t == Z else ((t, 1),)), refl(t)
        (p, fp), (q, fq) = map(norm, args)
        result, e = (merge if tag == '+' else product)(p, q)
        proof = P.link(P.both(fp, fq, add if tag == '+' else mul), e)
        assert D.data(proof) == (t, form(result)), (show(t), show(proof.f))
        return result, proof

    def identity(a, b):
        if a == b:
            return refl(a)
        x, e1 = norm(a)
        y, e2 = norm(b)
        if x != y:
            raise ValueError((x, y, show(a), show(b)))
        return P.link(e1, flip(e2))

    def adjust(p, x, y):
        b, a = D.data(p)
        if a != x:
            p = left(identity(a, x), p)
        if b != y:
            p = right(identity(b, y), p)
        return p

    def nonnegative(lhs, rhs, *proofs):
        combined = P.plus(*proofs)
        pos, neg = D.data(combined)
        withpad = adjust(P.plus(combined, pa(15, lhs)), add(lhs, neg), add(rhs, neg))
        rev = hyp(LT(rhs, lhs))
        return prove_by_contra(rev.f, add_lt(rev, neg), withpad)
    return identity, adjust, nonnegative
