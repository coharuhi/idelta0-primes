"""Binary induction for distributivity, commutativity and associativity of the convolution."""
from ringstep import *


def read_rules(name, count):
    ops, *facts = split(previous(name), count + 1)
    rules = {}
    for k, p in zip(arities, facts):
        register(rules, k, p)
    return ops, rules


def interchange(c, a, b, d, e):
    return combine(c.law('+a', a, b, X(d, e)),
       c.add(c.reflex(a), flip(c.law('+a', b, d, e))),
       c.add(c.reflex(a), c.add(c.law('+c', b, d), c.reflex(e))),
       c.add(c.reflex(a), c.law('+a', d, b, e)),
       flip(c.law('+a', a, d, X(b, e))))


def prove():
    ops, rules = read_rules('ringstep', 13)
    Z = W.Z

    def left_base(c, x, y):
        zero = c.add(c.law('*0', x), c.law('*0', y))
        return combine(c.law('*0', X(x, y)), flip(c.law('+0', Z)), flip(zero))

    def left_step(c, x, y, u, odd, ih):
        k = 'odd' if odd else 'even'
        a, b = M(x, u), M(y, u)
        mid = trans(c.shift(ih), flip(c.law('linear', a, b)))
        if odd:
            mid = trans(c.add(mid, c.reflex(X(x, y))), interchange(c, sh(a), sh(b), x, y))
        return combine(c.law(k, X(x, y), u), mid, flip(c.add(c.law(k, x, u), c.law(k, y, u))))
    prove_inductive(ops, rules, 'left', left_base, left_step)

    def comm_base(c, x):
        return trans(c.law('*0', x), flip(c.law('0*', x)))

    def comm_step(c, x, u, odd, ih):
        move = c.law('move', u, x)
        if not odd:
            return combine(c.law('even', x, u), c.shift(ih), flip(move))
        product = c.mul(c.law('last', u), refl(x))
        rhs = combine(product, c.law('left', sh(u), W.O, x), c.add(move, c.law('1*', x)))
        return combine(c.law('odd', x, u), c.add(c.shift(ih), refl(x)), flip(rhs))
    prove_inductive(ops, rules, '*c', comm_base, comm_step)

    def right(c, l, r, x, y, z):
        return combine(c.law('*c', x, X(y, z)), c.law('left', y, z, x), c.add(c.law('*c', y, x), c.law('*c', z, x)))
    establish(ops, rules, 'd', right)

    def assoc_base(c, x, y):
        return combine(c.law('*0', M(x, y)), flip(c.law('*0', x)), flip(c.mul(refl(x), c.law('*0', y))))

    def assoc_step(c, x, y, u, odd, ih):
        k = 'odd' if odd else 'even'
        a = M(y, u)
        first = c.law(k, M(x, y), u)
        out = c.mul(refl(x), c.law(k, y, u))
        mid = trans(c.shift(ih), flip(c.law('even', x, a)))
        if odd:
            mid = c.add(mid, c.reflex(M(x, y)))
            out = trans(out, c.law('d', x, sh(a), y))
        return combine(first, mid, flip(out))
    prove_inductive(ops, rules, '*a', assoc_base, assoc_step)
    return pack(ops, *rules.values())


if __name__ == '__main__':
    main(prove)
