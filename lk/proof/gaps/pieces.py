"""Generate ordinary LK arithmetic proofs of inequalities between differences of naturals."""
from linearorder import *
from dataclasses import dataclass
import smooth


def numeral(n):
    v = W.Z
    for _ in range(n):
        v = suc(v)
    return v


def plus0(a, b):
    if a == W.Z:
        return b
    if b == W.Z:
        return a
    return add(a, b)


def times0(x, y):
    if W.Z in (x, y):
        return W.Z
    if W.O == x:
        return y
    if W.O == y:
        return x
    return mul(x, y)


@dataclass(frozen=True)
class Signed:
    p: int
    m: int

    def __neg__(self):
        return Signed(self.m, self.p)

    def __add__(self, t):
        return Signed(plus0(self.p, t.p), plus0(self.m, t.m))

    def __sub__(self, t):
        return self + (-t)

    def __mul__(self, t):
        a, b, c, d = self.p, self.m, t.p, t.m
        return Signed(plus0(times0(a, c), times0(b, d)), plus0(times0(a, d), times0(b, c)))

    def __rmul__(self, c):
        return nat(numeral(c)) * self

    def sq(self):
        return self * self

    def nonneg(self):
        return LE(self.m, self.p)

    def zero(self):
        return EQ(self.p, self.m)

    def sq_proof(self):
        parts = self.sq()
        return move_terms(at(square_lemma, self.p, self.m), parts.m, parts.p)


def nat(x):
    return Signed(x, W.Z)


def pairvars(i):
    return Signed(*vv(i, 2))


def total(ts):
    result = nat(W.Z)
    for x in ts:
        result = result + x
    return result


def as_nonneg(pr):
    return Signed(*D.data(pr))


def rearrange(goal, *proofs):
    """Derive 0 <= goal by adding inequalities and cancelling equal polynomials."""
    all0 = P.plus(*proofs)
    pos, neg = D.data(all0)
    if pos == goal.p and neg == goal.m:
        return all0
    return weighted(goal.m, goal.p, all0)


def scale(n, pr):
    return P.scale(numeral(n), pr)


def nonnegative_product(left0, right0):
    a = as_nonneg(left0)
    b = as_nonneg(right0)

    def work(v, eq):
        raw = P.scale(v, right0)
        want = lambda y: (Signed(y, a.m) * b).nonneg()
        lemma = rearrange(Signed(add(a.m, v), a.m) * b, raw)
        return rw(eq, want, lemma)
    return smooth.gap_le(a.m, a.p, V(1187), left0, work)


def residual(g, U, M, d):
    rho = U - g
    bound = nat(d)
    terms = [(bound - rho).nonneg(), (bound + rho).nonneg(), LE(add(g.p, g.m), M)]
    plus, minus, abs0 = map(hyp, terms)
    # |rho| <= d implies rho^2 <= d^2 and g*rho <= (g+ + g-)*d.
    rho2 = nonnegative_product(plus, minus)
    cross = rearrange(nat(mul(M, d)) - g * rho, P.scale(g.p, plus), P.scale(g.m, minus), P.scale(d, abs0))
    cost = nat(d) * (4 * nat(M) + 10 * nat(d))
    goal = 16 * (g * U) + cost - 6 * g.sq() - 10 * U.sq()
    return intros(terms, rearrange(goal, scale(4, cross), scale(10, rho2)))


def shear(g, s, h, r, L, R):
    # The diagonal correction is included in the test transported by the shear.
    def test(g, h, L):
        return 8 * (g * h) - h.sq() - 4 * L
    diff = g - s
    goal = 16 * diff.sq() + test(g, h, L) - test(s, r, R) + h.sq() + 4 * L - 4 * R + 8 * (g * r) - 8 * (g * h)
    return rearrange(goal, (4 * diff + r).sq_proof())


def boundary(g, f, z):
    diff = g - f
    goal = 2 * diff.sq() + 10 * z.sq() + 8 * (g * z + f * z) - 16 * (g * z)
    return rearrange(goal, scale(2, (diff - 2 * z).sq_proof()), scale(2, z.sq_proof()))


def young(g, r):
    return rearrange(4 * g.sq() + 4 * r.sq() - 8 * (g * r), scale(4, (g - r).sq_proof()))


def root(path):
    sys.setrecursionlimit(10000)
    start(path)
    from weighted_normal import setup_normal
    global weighted, square_lemma, move_terms
    _, move_terms, weighted = setup_normal()
    a, b = vv(1160, 2)
    square_lemma = gens([a, b], P.nonnegative(a, b))
    vs = vv(1050, 12)
    g, s, h, r, L, T = [Signed(*vs[i:i + 2]) for i in range(0, 12, 2)]

    def step(tag, fn):
        p = fn()
        print(tag, W.proofs, flush=True)
        return p
    forms = [step('rho', lambda: residual(g, s, h.p, h.m)), step('shear', lambda: shear(g, s, h, r, L, T)),
           step('flip', lambda: boundary(g, s, h)), step('young', lambda: young(g, s))]
    return gens(vs, pack(*forms))


if __name__ == '__main__':
    W.finish(root(sys.argv[1]))
