"""Pack eight advice digits and evaluate any prescribed test on the image."""
from wordform import *
import wordform as W0, product as PP
from price import up


def init8(path):
    global Z, O, u, capacity
    W0.init(path)
    Z, O = W.Z, W.O
    u, capacity = vv(2770, 2)


def tree(digits, radix):
    n = len(digits)
    if n == 1:
        return digits[0]
    h = n // 2
    return PP.write_pair(up(radix, h.bit_length() - 1), tree(digits[:h], radix), tree(digits[h:], radix))


def test(fields, z):
    return R(sums.address(8, [*fields, z]), W.Z)


def predict(index, z):
    names = vv(2772, 8)
    return PP.exists_([(x, u) for x in names], AND(EQ(index, tree(names, u)), test(names, z)))


def theorem():
    old, proposed = vv(2780, 8), vv(2772, 8)
    z = V(2788)
    paid = hyp(LE(up(u, 3), capacity))
    pos = hyp(LT(Z, u))
    index = tree(old, u)
    limits = [hyp(LT(x, u)) for x in old]

    def collect(group, price):
        if len(group) == 1:
            return group[0]
        return collect([PP.packed(price, group[k], group[k + 1]) for k in range(0, len(group), 2)], PP.product_pos(price))
    price = lt_le(collect(limits, pos), paid)

    def extract(*items):
        low = list(items[:-1])
        eq, yes = split(items[-1])

        def invert(a, b, first, second, eq):
            if len(a) == 1:
                return [eq]
            h = len(a) // 2
            charge = pos
            for _ in range(h.bit_length() - 1):
                charge = PP.product_pos(charge)

            def fields(xs, ls):
                t = tree(xs, u)
                l = collect(ls[:h], pos)
                r = collect(ls[h:], pos)
                return PP.Parts(t, D.data(charge)[1], charge, (D.data(l)[0], D.data(r)[0]), (l, r), refl(t))
            left = fields(a, first)
            right0 = fields(b, second)
            right0.eq = eq
            right0.v = index if h == 4 else tree(a, u)
            eql, eqr = left.same(right0)
            return invert(a[:h], b[:h], first[:h], second[:h], eql) + invert(a[h:], b[h:], first[h:], second[h:], eqr)
        equal = invert(old, proposed, limits, low, eq)
        statement = yes
        for k, e in enumerate(equal):
            statement = rw(flip(e), lambda y: test(old[:k] + [y] + proposed[k + 1:], z), statement)
        return statement
    backward = wrap_ex(hyp(predict(index, z)), proposed, extract)
    forward = intro_exists(predict(index, z), list(zip(old, limits)), pair(refl(index), hyp(test(old, z))))
    works = gen(z, equiv(predict(index, z), test(old, z), backward, forward))
    return gens([u, capacity], intros([pos.f, paid.f], intro_all([(x, u) for x in old], pair(price, works))))


if __name__ == '__main__':
    init8(sys.argv[1])
    W.finish(theorem())
