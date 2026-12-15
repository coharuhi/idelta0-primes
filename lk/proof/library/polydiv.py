"""Common degree facts and bounded quotient/remainder predicates."""
from factorbound import *
degree_modules = ['adddegree', 'muldegree', 'factorbound']


class Domain(Module):
    def __init__(self):
        super().__init__()
        self.addition, self.product, self.factor = [self.prior(k) for k in degree_modules]

    def sumlaws(self, c, x, y, a):
        t = X(x, y)
        return split(law(self.addition, c.val(x), c.val(y), c.val(t), a, c.graph(t)), 3)

    def leading_product(self, c, x, y, a, b, hx, hy):
        return law(self.product, c.val(x), c.val(y), c.val(M(x, y)), a, b, hx, hy, c.graph(M(x, y)))

    def factors(self, c, x, y, px, py):
        return split(law(self.factor, c.val(x), c.val(y), c.val(M(x, y)), c.graph(M(x, y)), px, py), 5)


def qr(f, x, q, r):
    p = V(2750)
    return Bex(p, upper(mul(f, q)), AND(polymul(f, q, p), polyadd(p, r, x)))


def divided(f, a, x):
    q, r = vv(2751, 2)
    return Bex(q, upper(x), Bex(r, a, qr(f, x, q, r)))


def output(c, t, e):
    k, x, y = t
    return rw(e, lambda w: relation(k, c.val(x), c.val(y), w), c.graph(t))


def put_qr(c, f, x, q, r, e):
    t = M(f, q)
    z = X(t, r)
    goal = qr(c.val(f), c.val(x), c.val(q), c.val(r))
    return give(goal, c.val(t), c.bounds[c.val(t)], pair(c.graph(t), output(c, z, e)))


def read_qr(c, f, x, q, r, p):
    t = M(f, q)
    v = V(2753)

    def take(_, g):
        a, b = split(g)
        fix = rw(flip(c.match(t, v, a)), lambda j: polyadd(j, r, x), b)
        return c.match(X(t, r), x, fix)
    return get(p, v, take)


def lead_self(a, da):
    return pack(da, pa(15, a), add_pos_left(a, proj(da, 0)))
