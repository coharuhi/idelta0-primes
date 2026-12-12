"""Finite checks for Sections 3–5 and 9 of idelta0-sieve.md.

Run with Python 3.10+ and SymPy installed, with assertions enabled.
Fixed seeds make both sets of examples reproducible. These checks cover
finite combinatorial identities, not the proof in nonstandard models.
"""
from itertools import chain, combinations, product
from collections import Counter
import random
from math import comb, isqrt

from sympy import Poly, primerange, symbols

random_rows = random.Random(159378)
primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
totals = Counter()

def subsets(h, cap):
    for k in range(min(len(h), cap) + 1):
        yield from combinations(h, k)

def verify_trial():
    N = random_rows.choice([30, 99, 157, 256])
    groups = [primes[:2], primes[2:7], primes[7:]]
    caps = [2, 2, 4]
    # Force many collisions at one random row in each trial.
    center = random_rows.randrange(1, N + 1)
    forbid = {p: sorted({center % p} | {random_rows.randrange(p) for _ in range(random_rows.randrange(min(p - 1, 3)))}) for p in primes}
    colors = {p: {b: k for k, b in enumerate(forbid[p])} for p in primes}
    hits = {i: [tuple((p for p in G if i % p in forbid[p])) for G in groups] for i in range(1, N + 1)}

    def terms(j, k):
        """Enumerate both signs and verify the involution for each selection."""
        I = [0, 3 - j]
        for i in hits:
            h = hits[i]
            for marks in combinations(h[j], k):
                for choice in product(*(subsets(h[u], caps[u]) for u in I)):
                    sign = sum(map(len, choice)) % 2

                    def toggle(x):
                        for ix, u in enumerate(I):
                            if not h[u]:
                                continue
                            p = h[u][0]
                            opt = x[ix]
                            if p in opt or len(opt) < caps[u]:
                                return x[:ix] + (opt[1:] if p in opt else (p,) + opt,) + x[ix + 1:]
                        return None
                    y = toggle(choice)
                    unpaired = not h[0] and all((not h[u] or (len(choice[ix]) == caps[u] and h[u][0] not in choice[ix]) for ix, u in enumerate(I)))
                    assert unpaired == (y is None)
                    if y is None:
                        assert not sign
                        totals['unpaired'] += 1
                    else:
                        assert toggle(y) == choice and sum(map(len, y)) % 2 != sign
                        totals['paired'] += 1
                    col = lambda p: (p, colors[p][i % p])
                    yield (sign, tuple(map(col, chain.from_iterable(choice))), tuple(map(col, marks)))

    def progression_rows(key):
        """Solve the congruences by CRT and count the allowed positive rows."""
        d = 1
        a = 0
        for p, t in key:
            a += d * ((forbid[p][t] - a) * pow(d, -1, p) % p)
            d *= p
        return (N - a) // d + int(a > 0)
    for j in (1, 2):
        inc = Counter(((p, colors[p][i % p]) for i in hits for p in hits[i][j]))
        cur = Counter(terms(j, 0))
        for k in range(1, caps[j] + 1):
            nxt = Counter(terms(j, k))
            # Move the largest mark to the independent row.
            left = Counter({(s, u, v[:-1], v[-1]): w * N for (s, u, v), w in nxt.items()})
            right = Counter({(s, u, v, pi): w * t for (s, u, v), w in cur.items() for pi, t in inc.items() if not v or pi[0] > v[-1][0]})
            for key in left.keys() | right.keys():
                s, u, v, pi = key
                assert left[key] == N * progression_rows(u + v + (pi,))
                assert right[key] == progression_rows(u + v) * progression_rows((pi,))
                assert abs(right[key] - left[key]) <= 4 * N
                totals['marked comparisons'] += 1
            cur = nxt
    totals['trials'] += 1


def check_sieve():
    for _ in range(60):
        verify_trial()
    print(totals)
    for s in range(1, 101):
        F = 64 * s
        a = 128 * s
        ell = (256 * s - 1).bit_length()
        for b in [4096 * s * s, 4096 * s * s + 1, 8192 * s * s - 1, 10 ** 20 + 7]:
            low = (F - 1) * b // F
            m = (a - 1) * low
            delta_num = (1 << ell) * a * (b + 1) - ((1 << ell) - 1) * (a - 1) * (low - ell)
            assert delta_num * 24 * s <= m * (1 << ell) and m * 100 > 96 * a * b
    print('400 band coefficient bounds checked')


def check_polynomials():
    V = symbols('V')
    rng = random.Random(34709)
    checks = dict(instances=0, residues=0, split=0, evals=0)
    for r in range(1, 5):
        signs = list(product([-1, 1], repeat=r))
        for k in range(32):
            aa = sorted([rng.randint(1, 250) for _ in range(r)]) if k > 2 else [[1] * r, [4] * r, [2] * r][k]
            bs = [(r + 2) * 2 ** (i + 1) for i in range(r)]
            c = 1 - sum((isqrt(b * b * a) for b, a in zip(bs, aa)))
            # Multiply conjugate polynomials using the even and odd powers.
            co = [-c, 1]
            for a, b in zip(aa, bs):
                h = a * b * b
                s = [[0] * len(co), [0] * len(co)]
                for j, q in enumerate(co):
                    for i in range(j + 1):
                        s[(j - i) % 2][i] += q * comb(j, i) * h ** ((j - i) // 2)
                co = [0] * (2 * len(co) - 1)
                for u, sc in zip(s, [1, -h]):
                    for i, x in enumerate(u):
                        for j, y in enumerate(u):
                            co[i + j] += sc * x * y
            G = Poly(sum((x * V ** i for i, x in enumerate(co))), V)
            delta = int(G.discriminant())
            assert delta > 0
            for t in (1, 2, 3, 7, 23):
                val = -sum((v * (4 * t) ** (len(co) - 1 - i) for i, v in enumerate(co)))
                assert val > 1 and val % 4 == 3
                checks['evals'] += 1
            for p in primerange(3, 500):
                if delta % p == 0:
                    continue
                assert all((a % p for a in aa))

                def root(v):
                    q = 0
                    for u in co[::-1]:
                        q = (v * q + u) % p
                    return q == 0
                is_split = all((pow(a, (p - 1) // 2, p) == 1 for a in aa))
                assert sum(map(root, range(p))) == len(signs) * is_split
                checks['residues'] += 1
                checks['split'] += is_split
            checks['instances'] += 1
    print(checks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this script with assertions enabled.")
    check_sieve()
    check_polynomials()
