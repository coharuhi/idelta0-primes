"""Pay all accumulated tree errors with q^-32 of the appropriate unit."""
from terminal_data import *
from precision import power
from raised import grow_le, growth_le
from tight_energy import small_variance


class Bill:
    def __init__(self, q, n, w):
        self.q, self.n, self.w = q, n, w
        self.K = K = mul(w, w)
        self.s = s = rep(q, 6)
        self.f = f = twice(W.O)
        self.D = D0 = rep(q, 7)
        self.C = C = mul(w, s)
        self.e = e = mul(w, f)
        self.L = L = cell(mul(power(q, 10), C))
        self.A = mul(K, s)
        self.E = scaled_error(n, f, e, w, W.O)
        self.F = scaled_error(n, mul(K, f), e, W.O, w)
        self.G = product_noise(n, C, mul(K, f), e, mul(L, f), s, D0)
        self.Q = power(q, 31)
        self.R = rep(q, 5)
        self.P = power(q, 30)
        self.H = mul(C, C)
        self.cost = mul(D0, self.H)

    def prices(self, T):
        return [LE(mul(self.R, x), y) for x, y in [(self.E, self.C), (self.F, self.A), (self.G, self.cost), (T, self.C)]]

    def assumptions(self, T):
        return [LE(num(12), self.q), LT(self.n, rep(self.q, 3)), LE(mul(power(self.q, 40), T), self.C)]


def positive_q(q, h):
    return lt_le(pa(6), setup_normal()[2](W.O, q, h, pa(5, num(11))))


def positive_mul(px, py):
    return L(pa(9, D.data(px)[1]), D.mul_l(px, py))


def prove():
    q, n, w, T = vs = vv(1160, 4)
    B = Bill(q, n, w)
    hs = B.assumptions(T)
    low, length, drift = map(hyp, hs)
    pq = positive_q(q, low)
    norm, adj, derive = setup_normal()

    def climb(a, b):
        if a == b:
            return pa(15, power(q, a))
        return adj(D.factor(lt_le(pq, grow_le(pq, (b - a).bit_length() - 1)), power(q, a)), power(q, a), power(q, b)) if (b - a) & (b - a - 1) == 0 else le_le(climb(a, a + 1), climb(a + 1, b))
    # 4 n q^32 <= q^41 <= q^64.
    four = derive(num(4), q, low, pa(5, num(8)))
    small = adj(prod_bound(prod_bound(four, weak_lt(length)), pa(15, B.R)), multiply(num(4), n, B.R), power(q, 41))
    paid = le_le(small, climb(41, 64))
    first = adj(P.scale(w, paid), *terms(B.prices(T)[0]))
    second0 = adj(P.scale(B.K, paid), *terms(B.prices(T)[1]))
    # q^32 G <= (48 + 16) q^40 q^192 W^2 <= q^256 W^2.
    common = multiply(power(q, 192), B.K)

    def amount(k, degree):
        raw = prod_bound(prod_bound(weak_lt(length), pa(15, B.R)), climb(degree, 192))
        return adj(P.scale(mul(num(k), B.K), raw), multiply(num(k), n, B.R, power(q, degree), B.K),
            multiply(num(k), power(q, 40), common))
    subtotal = adj(P.plus(amount(48, 192), amount(16, 148)), mul(B.R, B.G), multiply(num(64), power(q, 40), common))
    coeff = derive(num(64), rep(q, 1), growth_le(low, 1), pa(5, num(80)))
    final = adj(P.scale(mul(power(q, 40), common), coeff), D.data(subtotal)[0], multiply(power(q, 42), common))
    end = adj(P.scale(common, climb(42, 64)), D.data(final)[0], B.cost)
    third = le_le(subtotal, le_le(final, end))
    last = le_le(prod_bound(climb(32, 40), pa(15, T)), drift)
    out = pack(first, second0, third, last)
    assert out.f == conj(*B.prices(T))
    return gens(vs, intros(hs, out))


if __name__ == '__main__':
    run(prove)
