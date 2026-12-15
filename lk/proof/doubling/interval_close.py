"""Close the original interval premise using the common design and all three levels."""
from all_levels import *


def family_hypothesis():
    ctx = public()[:6]
    actual = at(hyp(statement('guarded_factory')), *ctx)
    return W.All(ctx, IF(-W.expr[actual.f][1], ready_formula(ctx)))


def prove(book, levels, installed):
    setup_arrays()
    fields, ctx, fs = base_keys()
    h, b, Q, J, r, aux = ctx
    q, m0, C, s, f = coords(ctx)
    first, conditions, short, large, exists, money, remaining = open_interval()
    section = hyp(statement('drift_closed'))
    arithmetic = hyp(statement('top_arithmetic'))
    factory = hyp(family_hypothesis())
    start, second, tag, other = map(hyp, conditions[-4:])
    given = [*map(hyp, conditions[:-4]), le_le(D.in_sum(Q, Q), start), tag]
    design0 = law(arithmetic, *fields, *given)
    fees = split(law(book, *fields, *given), 3)[-1]
    bounded, positive, prec, paid, _ = split(fees, 5)

    def complete(data):
        ready = law(factory, *ctx, data)
        actual = law(levels, section, *fs, *given, ready)
        tests, _ = obligations(precision_scale(q))
        padded = intro_all([(r, suc(mul(q, q)))], intros(tests, actual))
        distinguish(padded.f, remaining)
        coded = give(money, f, prec, pair(paid, padded))
        result = give(exists, power(q, 54), bounded, pair(positive, coded))
        return choose(large, aux, result)
    solved = unpack(design0, aux, complete)
    statement0 = gen(b, intros(first, intro_all(first_slots(fields), intros(conditions, intro(-short, solved)))))
    distinguish(statement0.f, -W.expr[installed.f][1])
    return intros([section.f, arithmetic.f, factory.f], use(installed, statement0))


if __name__ == '__main__':
    certify(prove)
