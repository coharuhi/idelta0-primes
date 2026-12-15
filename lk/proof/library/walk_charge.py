"""Reproduce the 27-test bill of S210 using the actual center, grid and path scales."""
from word_data import *
from precision import power


def path(x, i):
    if i >= 4:
        return W.O
    return add(x, W.O if i >= 2 else W.Z)


def charge_terms(q, x, w, s, e, F, f, others):
    n = row(x)
    c = mul(w, s)
    d = epsilon(x, w, e)
    m = mul(num(4), c)
    price = mul(F, mul(d, add(mul(num(4), m), mul(num(10), d))))
    fee = cross_bounds(c, mul(w, e), F)[1]
    eps = [*others[:2], fee]
    taxes = []
    for i, err in enumerate(others[2:]):
        eps.extend([err, err])
        taxes.append(mul(path(x, i), mul(n, twice(twice(err)))))
    cut = mul(cell(c), f)
    for i, k in enumerate([twice(twice(x)), x, x, n]):
        diag = mul(k, cut)
        full = mul(k, diag)
        eps.extend([diag, full] if i == 3 else [full, diag])
        taxes.append(mul(k, mul(k, mul(n, twice(cut)))))
    rates = [1] * 8 + [4, 2, 2, 10]
    weights = [510, 512, 1024] + [r for r in rates for _ in range(2)]
    bill = [mul(num(a), twice(t)) for a, t in zip(weights, eps)]
    allowance = [mul(num(a), t) for a, t in zip(rates, taxes)]
    return price, bill, allowance


def budget(q, x, w, s, e, F, f, others):
    price, bill, taxes = charge_terms(q, x, w, s, e, F, f, others)
    return add(add(price, mul(row(x), total(bill))), total(taxes))


def required(q, x, w, s, e, F, f, others):
    return [LE(num(12), q), LE(row(x), power(q, 8)), LE(power(q, 64), s), LE(e, twice(W.O)), LE(power(q, 96), F),
            LE(f, twice(W.O)), *[LE(err, mul(power(q, 24), mul(mul(w, s), mul(w, s)))) for err in others]]
