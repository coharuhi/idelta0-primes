"""Combine the oracle-independent plan and the new code, retaining witness order."""
from pull175 import *


def at_witness(p, schedule, fn):
    """Descend a telescope of existential witnesses and keep its initial conjuncts."""
    if not schedule:
        return fn(p)
    var, skip, *kind = schedule[0]
    x = V(var)
    assert W.expr[p.f][:2] == ('E', x)

    def enter(data):
        *initial, last = split(data, skip + 1)
        result = at_witness(last, schedule[1:], fn)
        done = pack(*initial, result)
        return choose(E(x, done.f), x, done)
    return unpack(p, x, enter)


def stages0():
    return [(1200, 0), (1201, 0), (1202, 0), (1203, 0), (1204, 0)]


def stages1():
    return [(3852, 1), (401, 6), (1762, 10), (3, 1), (2712, 1), (2713, 1), (2714, 1), (2715, 1)]


def stages2():
    return [(2310, 2), (2182, 1), (2183, 3), (2184, 1), (2185, 3)]


def prove(plan, lifted):
    setup_arrays()
    a, n = V(2430), V(2731)
    m, s = vv(850, 2)
    hi, lo = original_frame()
    x = twice(V(1800))

    def size(data):
        info, rest = split(data)
        frame0 = split(info, 9)[:4]

        def design(p):
            cert, huge, small, all_n = split(p, 4)
            bs = split(cert, 17)
            hs, _ = body(at(all_n, n).f, [], 2)
            pos, reach = map(hyp, hs)
            upto = le_le(D.in_sum(n, n), reach)
            frame1 = [*frame0, *bs[:11], upto]

            def widths(data0):
                dy0, jp, jx, nx, ny, next0 = split(data0, 6)

                def case(guards):
                    source = at(lifted, *plan_args(), m, s)
                    first = [*split(guards, 52), *frame1, bs[-1], jx]
                    extra = [LE(s, upper_scale(x)), *layout_inputs(n, m)]
                    for u in [*first, *map(hyp, extra)]:
                        distinguish(-W.expr[source.f][1], u.f)
                        source = use(source, u)
                    return gens([m, s], intros(extra, source))
                finish = at_witness(next0, stages2(), case)
                return pack(dy0, jp, jx, nx, ny, finish)
            widths0 = at_witness(law(all_n, n, pos, reach), [(2412, 1), (2413, 1)], widths)
            return pack(cert, huge, small, gen(n, intros(hs, widths0)))
        return pair(info, at_witness(rest, stages1(), design))
    return gen(a, at_witness(at(plan, a), [(1800, 3), *stages0()], size))


if __name__ == '__main__':
    certify(prove)
