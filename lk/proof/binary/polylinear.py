"""The XOR group and linearity of the shift on the actual binary codes."""
from polyrules import *


def prove():
    ops = previous('polyops')
    rules = {}

    def addlaw(c, l, r, *xs):
        return extensional(c.val(l), c.val(r), lambda i, di: c.sum_identity(l, r, i, di, xs))
    for name in ['+0', '++', '+c', '+a']:
        establish(ops, rules, name, addlaw)
    O = W.O

    def linear(c, l, r, x, y):
        w = c.val(X(x, y))
        low = join(c.at_bit(l, O, Y.dy_one()), boole(iff(xor(bit(O, twice(x)), bit(O, twice(y))), bit(O, twice(w))),
              [bit(O, twice(a)) for a in (x, y, w)], *[lowbit(a, False) for a in (x, y, w)]))

        def high(i, di):
            return join(c.at_bit(l, twice(i), dbl(i, di)), xor_lift(highbit(x, False, i, di), highbit(y, False, i, di)),
                        reflect(c.at_bit(X(x, y), i, di)), reflect(highbit(w, False, i, di)))
        return by_bits(c.val(l), c.val(r), low, high)

    def lastbit(c, l, r, x):
        low = join(same_bit(bit(O, l)),
             boole(iff(bit(O, l), xor(bit(O, twice(x)), bit(O, O))), [bit(O, l), bit(O, twice(x)), bit(O, O)],
                   lowbit(x, True), lowbit(x, False), rw(eq(make(W.Z, True), O), lambda a: bit(O, a), lowbit(W.Z, True))),
             reflect(c.at_bit(r, O, Y.dy_one())))

        def high(i, di):
            h = twice(i)
            dh = dbl(i, di)
            zero = blank(h, O, dh, le_lt(use(pa(7, i), proj(di, 0)), add_pos_left(i, proj(di, 0))))
            tail = boole(iff(bit(h, twice(x)), xor(bit(h, twice(x)), bit(h, O))), [bit(h, twice(x)), bit(h, O)], zero)
            return join(highbit(x, True, i, di), reflect(highbit(x, False, i, di)), tail, reflect(c.at_bit(r, h, dh)))
        return by_bits(c.val(l), c.val(r), low, high)
    establish(ops, rules, 'linear', linear)
    establish(ops, rules, 'last', lastbit)
    return pack(*rules.values())


if __name__ == '__main__':
    main(prove)
