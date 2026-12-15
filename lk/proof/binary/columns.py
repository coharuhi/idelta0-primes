"""The divisor incidence relation. A column has an ordinary quotient f and a within-block mask i."""
from divtools import *
algebra_modules = [*degree_modules, 'domainlaws', 'divisionpoly', 'uniqueqr', 'divorder', 'annihilator',
                 'primepoly', 'primarypoly', 'newdivisor', 'primarygain']


class GainDomain(PrimaryDomain):
    def __init__(self):
        super().__init__()
        self.new = self.prior('newdivisor')
        self.gain = self.prior('primarygain')


def offset(m, f):
    return mul(m, f)


def width(m):
    return twice(mul(m, m))


def slot(m, f, i):
    return add(offset(m, f), i)


def label(f, i):
    p = V(2930)
    return Bex(p, suc(f), conj(primary(f, p), dy(i), LE(twice(i), p)))


def mark(m, g, j):
    f, i = vv(2931, 2)
    return Bex(f, twice(m), Bex(i, m, conj(EQ(j, slot(m, f, i)), label(f, i), divides(f, g))))


def mask(e, i):
    return AND(dy(i), LT(i, e))


def placed(m, c, pred, j):
    i = V(2933)
    return Bex(i, m, AND(EQ(j, add(c, i)), pred(i)))


def difference(n, m, c, A, B, T):
    j = V(2934)
    return Ball(j, n, AND(IF(B(j), A(j)), iff(AND(A(j), -B(j)), placed(m, c, T, j))))


def fit(m, f, pm, lf):
    up = D.times_l(pm, D.discard(f, twice(m), lf))
    return right(pa(14, m, m, m), left(D.succmul(m, f), up))


def past(m, f, pm, ge):
    return left(pa(14, m, m, m), D.times_l(pm, ge))


def same_slot(m, pm, j, f, i, li, ei, d, k, lk, ek):
    match = D.compare(pm, f, d, *D.under(m, j, pm, f, i, li, ei), *D.under(m, j, pm, d, k, lk, ek))
    fix = combine(flip(ei), ek, lift(flip(match), lambda v: slot(m, v, k)))
    return match, cancel_left(fix, i, k)
