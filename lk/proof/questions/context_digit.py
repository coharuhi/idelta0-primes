"""Injective coding of four K-digits, with the threshold in the second coordinate."""
from period_means import *
from bitappend import equiv


def code(K, args):
    v, *rest = args
    for t in rest:
        v = add(mul(K, v), t)
    return v


def question(args, t, y):
    return tagged(237, [*args, t, y], W.Z)


def coded(K, a, t, y, F=question):
    digits = vv(3914, 4)
    return nested(ran(digits, K), AND(EQ(a, code(K, digits)), F(digits, t, y)))


def split_digit(K, p, a, b, h, l, r):
    x, u = a
    y, v = b
    total = add(mul(K, x), u)
    left0 = D.under(K, total, p, x, u, l, refl(total))
    right0 = D.under(K, total, p, y, v, r, h)
    hi = D.compare(p, x, y, *left0, *right0)
    lo = cancel_left(trans(h, lift(flip(hi), lambda m: add(mul(K, m), v))), u, v)
    return hi, lo


def prove():
    K, t, y = vv(918, 3)
    args = vv(921, 4)
    lp = LT(W.Z, K)
    p = hyp(lp)
    idx = ran(args, K)
    facts = [hyp(LT(*xy)) for xy in idx]
    a = code(K, args)
    lt = facts[0]
    for j in range(1, 4):
        prefix = code(K, args[:j])
        _, short = D.under(K, code(K, args[:j + 1]), p, prefix, args[j], facts[j], refl(code(K, args[:j + 1])))
        lt = lt_le(short, P.scale(K, D.discard(*D.data(lt), lt)))
    bound = H(eq(D.data(lt)[1], rep(K, 2)), lt)
    raw = coded(K, a, t, y)
    target = question(args, t, y)

    def check(*ps):
        *ls, rest = ps
        high, pr = split(rest)
        alt = vv(3914, 4)
        match = []
        for j in (3, 2, 1):
            high, low = split_digit(K, p, (code(K, args[:j]), args[j]), (code(K, alt[:j]), alt[j]), high, facts[j], ls[j])
            match.insert(0, low)
        for j, e in enumerate([high, *match]):
            pr = rw(flip(e), lambda v: question(args[:j] + [v] + alt[j + 1:], t, y), pr)
        return pr
    have = wrap_ex(hyp(raw), vv(3914, 4), check)
    back = witness(raw, *[z for x, l in zip(args, facts) for z in (x, l)], pair(refl(a), hyp(target)))
    return gen(K, intro(lp, intro_all(idx, pair(bound, gens([t, y], equiv(raw, target, have, back))))))


if __name__ == '__main__':
    run(prove)
