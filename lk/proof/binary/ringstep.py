"""Compile one binary induction on the last polynomial argument of an equation."""
from polyrules import *


def binary_induction(t, prop, zero, advance, offset=2710):
    i, u = vv(offset, 2)

    def step(ih):
        def nonzero(pt):
            def digit(odd, e):
                def positive(pu):
                    lt = add_pos_left(u, pu)
                    if odd:
                        lt = lt_trans(lt, at(D.gt, twice(u)))
                    return H(flip(e), lt)
                small = caseZero(u, lambda h: L(h, pt), positive)
                here = advance(u, odd, ih(u, small))
                return rw(flip(e), prop, here)
            return binary_cases(t, u, digit)
        return caseZero(t, lambda h: rw(h, prop, zero), nonzero)
    return strong(t, prop, step, i)


def prove_inductive(ops, rules, name, base, advance):
    *args, t = parameters(name)

    def pair_at(y):
        return define(name, *args, y)

    def prop(y):
        return statement(*pair_at(y))

    def calculate(y, fn):
        c = Calc(ops, rules)
        return c.close(*pair_at(y), lambda: fn(c))
    seed = calculate(W.Z, lambda c: base(c, *args))

    def step(u, odd, ih):
        def derive(c):
            old = c.instance(ih, *pair_at(u))
            return advance(c, *args, u, odd, old)
        return calculate(make(u, odd), derive)
    register(rules, name, gens(args, binary_induction(t, prop, seed, step)))


def setup_rules(ops, lin, hor):
    rules = dict(zip(list(arities)[:6], split(lin, 6)))

    def from_horner(c, l, r, x, *args):
        zero, _, rec = split(at(hor, x), 3)
        if not args:
            return law(zero, c.val(l), c.graph(l))
        y = args[0]
        u = M(x, y)
        side = 0 if len(r) == 2 else 1
        g = proj(law(rec, y, c.val(u), c.graph(u)), side)
        if not side:
            return law(g, c.val(l), c.graph(l))
        return law(g, c.val(l), c.val(r), c.graph(l), c.graph(r))

    def from_left(c, l, r, x):
        return law(proj(proj(at(hor, x), 1), 0), c.val(l), c.graph(l))
    for k in ['*0', '0*', 'even', 'odd']:
        establish(ops, rules, k, from_left if k == '0*' else from_horner)

    def one(c, l, r, x):
        z = W.Z
        zero = trans(c.shift(c.law('*0', x)), pa(1, z))
        lhs = c.mul(refl(x), eq(W.O, make(z, True)))
        return combine(lhs, c.law('odd', x, z), c.add(zero, refl(x)), c.law('+c', z, x), c.law('+0', x))
    establish(ops, rules, '*1', one)

    def one_step(c, u, odd, ih):
        lower = c.shift(ih)
        if odd:
            lower = combine(c.add(lower, refl(W.O)), flip(c.law('last', u)))
        return trans(c.law('odd' if odd else 'even', W.O, u), lower)
    prove_inductive(ops, rules, '1*', lambda c: c.law('*0', W.O), one_step)

    def shift_step(c, x, u, odd, ih):
        mid = c.shift(ih)
        if odd:
            mid = trans(c.add(mid, refl(twice(x))), c.law('linear', sh(M(x, u)), x))
        k = 'odd' if odd else 'even'
        return combine(c.law(k, twice(x), u), mid, flip(c.shift(c.law(k, x, u))))

    def shift_base(c, x):
        return combine(c.law('*0', twice(x)), flip(pa(1, W.Z)), flip(c.shift(c.law('*0', x))))
    prove_inductive(ops, rules, 'move', shift_base, shift_step)
    return rules


def prove():
    ops = previous('polyops')
    rules = setup_rules(ops, previous('polylinear'), previous('horner'))
    return pack(ops, *rules.values())


if __name__ == '__main__':
    main(prove)
