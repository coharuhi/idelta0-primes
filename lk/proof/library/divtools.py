"""Operations on divisibility witnesses in the polynomial domain."""
from polydiv import *
from definitions import Least


def divides(f, g):
    v = V(2770)
    return Bex(v, upper(g), polymul(f, v, g))


def nonzero(p):
    return lt_trans(pa(6), p)


def phase1(mod):
    mod.ex = mod.prior('divisionpoly')
    mod.unique = mod.prior('uniqueqr')


def times_pos(mod, c, x, y, e, p):
    # e : x*y=z,  p : z > 0
    def left0(h):
        err = combine(flip(e), c.mul(flip(h), c.reflex(y)), c.law('0*', y))
        return reject(H(err, p), LT(W.Z, c.val(x)))

    def right0(h):
        err = combine(flip(e), c.mul(c.reflex(x), flip(h)), c.law('*0', x))
        return reject(H(err, p), LT(W.Z, c.val(y)))
    return caseZero(c.val(x), left0, lambda q: q), caseZero(c.val(y), right0, lambda q: q)


def safe_upper(z):
    return lt_trans(max0(z), add_pos_left(suc(z), at(D.zgt, z)))


def fit_upper(lt):
    x, z = D.data(lt)
    return lt_trans(lt, safe_upper(z))


def divide_on(mod, c, f, v, x, e, pf):
    # e : f*v=x and f>0. Rebind the quotient at the uniform size bound.
    a, b, w = map(c.val, (f, v, x))

    def positive(pv):
        lt = mod.factors(c, f, v, pf, pv)[2]
        return lt_trans(H(lift(e, twice), lt), twice_lt(max0(w)))
    size = caseZero(b, lambda h: L(h, twice_pos(at(D.zgt, w))), positive)
    return give(divides(a, w), b, size, output(c, M(f, v), e))


def from_product(mod, c, f, v, x, e, px):
    return divide_on(mod, c, f, v, x, e, times_pos(mod, c, f, v, e, px)[0])


def self_div(c, x):
    return give(divides(x, x), W.O, le_lt(use(pa(7, suc(x)), at(D.zgt, x)), add_pos_left(suc(x), at(D.zgt, x))),
                output(c, M(x, W.O), c.law('*1', x)))


def one_div(c, x):
    return give(divides(W.O, x), x, safe_upper(x), output(c, M(W.O, x), c.law('1*', x)))


def short_multiple(mod, c, a, b, z, g, pz):
    e = c.match(M(a, b), z, g)
    pa0, pb = times_pos(mod, c, a, b, e, pz)
    _, la, lb, strict_b, strict_a = mod.factors(c, a, b, pa0, pb)
    return pack(pa0, pb, H(lift(e, twice), la), H(lift(e, twice), lb),
        intro(LT(W.O, a), H(e, use(strict_b, hyp(LT(W.O, a))))),
        intro(LT(W.O, b), H(e, use(strict_a, hyp(LT(W.O, b))))))


class DivDomain(Domain):
    def __init__(self):
        super().__init__()
        self.size, self.cancel, self.basic = split(self.prior('domainlaws'), 3)
        phase1(self)

    def product_facts(self, a, b, z, g, pz):
        return split(use(proj(law(self.size, a, b, z, g), 0), pz), 6)

    def factor_of(self, a, b, z, g, pa0):
        return use(proj(law(self.size, a, b, z, g), 1), pa0)

    def reflexive(self, x):
        return proj(at(self.basic, x), 0)

    def unit(self, x):
        return proj(at(self.basic, x), 1)

    def cancel_eq(self, c, a, b, d, e, pa0):
        t = M(a, b)
        return law(self.cancel, c.val(a), c.val(b), c.val(d), c.val(t), pa0, c.graph(t), output(c, M(a, d), flip(e)))


def multiple(f, t, y):
    v = V(2784)
    return Bex(v, upper(mul(t, y)), AND(polymul(t, y, v), divides(f, v)))


def put_multiple(c, f, t, y, p):
    z = M(t, y)
    return give(multiple(c.val(f), c.val(t), c.val(y)), c.val(z), c.bounds[c.val(z)], pair(c.graph(z), p))


def read_multiple(c, f, t, y, h):
    v = V(2785)

    def take(_, g):
        eq0 = c.match(M(t, y), v, proj(g, 0))
        return rw(flip(eq0), lambda r: divides(f, r), proj(g, 1))
    return get(h, v, take)


class DivOrder(DivDomain):
    def __init__(self):
        super().__init__()
        self.order, self.transitive = split(self.prior('divorder'))

    def below(self, x, z, pz, g):
        return split(law(self.order, x, z, pz, g))

    def via(self, x, y, z, pz, g, h):
        return law(self.transitive, x, y, z, pz, g, h)


def irreducible(p):
    u = V(2890)
    return AND(LT(W.O, p), Ball(u, p, IF(LT(W.O, u), -divides(u, p))))


def has_prime(g):
    p = V(2891)
    return Bex(p, suc(g), AND(irreducible(p), divides(p, g)))


def primary(f, p):
    u = V(2892)
    return conj(irreducible(p), LT(W.O, f),
                Ball(u, suc(f), chain(LT(W.O, u), divides(u, f), divides(p, u))))


def owner(f):
    p = V(2893)
    return Bex(p, suc(f), primary(f, p))


class AnnDomain(DivOrder):
    def __init__(self):
        super().__init__()
        self.least = self.prior('annihilator')

    def prime_factor(self, p, d, hp, large, div):
        lim = self.below(d, p, nonzero(proj(hp, 0)), div)[1]

        def fail(lt):
            return absurd(div, law(proj(hp, 1), d, lt, large), EQ(d, p))
        return with_le(lim, fail, lambda e: e)


class PrimeDomain(AnnDomain):
    def __init__(self):
        super().__init__()
        self.choose_prime, self.prime = split(self.prior('primepoly'))

    def dominant(self, f, p, hf, u, big, uf):
        _, hi, each = split(hf, 3)
        le = self.below(u, f, nonzero(hi), uf)[1]
        return law(each, u, under(le), big, uf)

    def own(self, f, p, hf):
        return self.dominant(f, p, hf, f, split(hf, 3)[1], self.reflexive(f))


def gained(f, g, h):
    return AND(divides(f, g), -divides(f, h))


def primary_gain(p, g, h):
    f = V(2910)
    return Bex(f, suc(g), AND(primary(f, p), gained(f, g, h)))


class PrimaryDomain(PrimeDomain):
    def __init__(self):
        super().__init__()
        self.parent, self.only, self.coprime = split(self.prior('primarypoly'), 3)
