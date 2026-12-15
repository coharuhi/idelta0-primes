"""Supply the maximal layout and all 71 numerical guards without any leaf test."""
from all_periods import telescope, tree_graph
from trees175 import *
from top_capacity import *
from top_numbering import top_data
from covered_layout import site


def program_vars():
    return [v for v in plan_args() if v not in (V(2430), V(2731))]


def data_fields():
    h, b, m, J, Q = fs = top_parameters()
    return fs, [v for v, _ in layout_vars(h, b, Q)]


def inputs(fs, idx):
    h, b, m, J, Q = fs
    n0, m0, H1, n = idx
    M, A, loc = site(h, b, Q, Q, *idx)
    q = radix(up(h))
    return [*(request_size(h, b) if v == V(2430) else n if v == V(2731) else v for v in plan_args()), M, rep(q, 6)]


def peel_program(p):
    for x in program_vars():
        assert W.expr[p.f][:2] == ('E', x)
        p = hyp(W.expr[p.f][2])
    return p


def prove(tables, capacity, plan):
    setup_arrays()
    fields, idx = data_fields()
    h, b, m, J, Q = fields
    n0, m0, H1, n = idx
    q = radix(up(h))
    hs = outer_hs(*fields)
    given = list(map(hyp, hs))
    source = law(tables, *fields, *given)
    instance = at(plan, request_size(h, b))

    def arithmetic(p):
        _, maximal, rest = split(p, 3)

        def frame0(data):
            info, next0 = split(data)
            initial = split(info, 9)[:4]

            def placed(status):
                cert, _, _, ready = split(status, 4)
                data = split(cert, 17)
                extra = [maximal, *initial, *data[:11], data[13], proj(data[14], 0)]

                def numbered(table):
                    *clock, end, pos, each, same, diff, cover = split(table, 11)
                    source = law(capacity, *fields, *idx, *size_parameters(), *given, pos, end, *clock[:4], *extra)
                    _, reach, room, _, price = split(source, 5)
                    legal = law(ready, n, pos, reach)

                    def widths(data0):
                        dy0, jp, jx, nx, ny, next0 = split(data0, 6)

                        def selected(guards):
                            full = pack(*split(guards, 52), *initial, *data[:11], le_le(D.in_sum(n, n), reach), data[-1], jx, price)
                            raw = read_goal('pull175')
                            before = at(hyp(W.expr[raw][2]), *inputs(fields, idx))
                            num_inputs = body(before.f, [], 71)[0]
                            distinguish(full.f, conj(*num_inputs))
                            return pack(table, le_lt(pa(5, rep(q, 15)), room), full)
                        return telescope(next0, stages2(), selected)
                    return telescope(legal, [(2412, 1), (2413, 1)], widths)
                return telescope(source, [(W.expr[x][1], 1) for x in idx], numbered)
            return telescope(next0, stages1(), placed)
        return telescope(rest, stages0(), frame0)
    final = telescope(instance, [(1800, 1)], arithmetic)
    return gens(fields, intros(hs, final))


if __name__ == '__main__':
    certify(prove)
