"""Eliminate both word codes, both variance codes and the common layout."""
from joint_estimate import *


def without(p, variables, action):
    if not variables:
        return action(p)
    return unpack(p, variables[0], lambda rest: without(rest, variables[1:], action))


def prove(affine, joint):
    setup_arrays()
    a, b = actuals()
    section = hyp(statement('drift_closed'))
    hs = actual_hs(*a.fields)
    known = law(section, *a.fields, *map(hyp, hs))
    low = hyp(LT(a.section, a.q))
    high = hyp(LT(b.section, b.q))

    def take(*ar):
        info = ar[-1]
        extra, end, each, same, diff, valid, prices, branch0 = split(info, 8)
        guards = [*map(hyp, hs), end, each, same, diff, extra]

        def codes(s, action):
            ends, steps, selected = split(at(branch0, *s.params), 3)

            def first(terms):
                chosen, frame0, all0, drift, rest = split(terms, 5)

                def second(data):
                    full, rule, terminal = split(data, 3)
                    return action(frame0, ends, all0, drift, full, terminal)
                return without(rest, s.bank_names, second)
            return without(selected, s.fs[15:], first)

        def read_left(frame0, ends, all0, drift, full, terminal):
            common = [*guards, frame0, ends, all0]
            direct = intro(low.f, law(affine, *a.fs, *common, drift, low))

            def read_right(frame1, ends1, all1, drift1, full1, terminal1):
                both = law(joint, *all_arguments(), *common, ends1, all1, full, full1, frame1,
                         drift, terminal, low, drift1, terminal1, high)
                return intros([low.f, high.f], both)
            return pair(direct, codes(b, read_right))
        return codes(a, read_left)
    answer = wrap_ex(known, a.idx, take)
    return intro(section.f, gens([*a.fields, *a.params, b.section], intros(hs, answer)))


if __name__ == '__main__':
    certify(prove)
